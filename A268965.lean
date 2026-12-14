/- OEIS A268965, closed form conjectured by Colin Barker (2019).
   All n-by-2 grids are counted here, without a recurrence assumption.
   Only Lean's implicit Init import is needed. -/
namespace A268965

inductive Digit where
  | zero | one | two
open Digit

def value : Digit → Nat
  | zero => 0
  | one  => 1
  | two  => 2

inductive Grid : Nat → Type where
  | empty : Grid 0
  | row {n : Nat} : Digit → Digit → Grid n → Grid (n+1)

-- Sum a weight over the three disjoint choices for a cell.
def sum3 (f : Digit → Nat) : Nat := f zero + f one + f two

-- Structural finite sum: every grid has a unique first row and remainder.
def sumGrids : (n : Nat) → (Grid n → Nat) → Nat
  | 0, f => f .empty
  | n+1, f => sum3 fun l => sum3 fun r =>
      sumGrids n fun tail => f (.row l r tail)

def hit (x y : Digit) : Nat := if value x + value y = 2 then 1 else 0

-- The previous row's right cell touches this row's left cell.
def incoming : Option Digit → Digit → Nat
  | none, _ => 0
  | some p, l => hit p l

def hits {n : Nat} (prev : Option Digit) : Grid n → Nat
  | .empty => 0
  | .row l r tail => incoming prev l + (hit l r + hits (some r) tail)

def count (n : Nat) : Nat :=
  sumGrids n fun g => if hits none g ≤ 1 then 1 else 0

-- Extend a fixed prefix. 'used' counts hits already seen in the prefix.
def ways (n : Nat) (prev : Option Digit) (used : Nat) : Nat :=
  sumGrids n fun g => if used + hits prev g ≤ 1 then 1 else 0

theorem step (n : Nat) (p : Option Digit) (u : Nat) :
    ways (n+1) p u = sum3 (fun l => sum3 fun r =>
      ways n (some r) (u + incoming p l + hit l r)) := by
  simp only [ways, sumGrids, hits, Nat.add_assoc]

theorem zero_sum (n : Nat) : sumGrids n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumGrids, ih, sum3, Nat.add_zero]

theorem over (n : Nat) (p : Option Digit) (u : Nat) (hu : 2 ≤ u) :
    ways n p u = 0 := by
  have reject (g : Grid n) : ¬ u + hits p g ≤ 1 := by omega
  simp only [ways, reject, if_false, zero_sum]

-- Given a predecessor, a row adds zero hits in four ways, one in
-- four ways and two in one way. The distribution is independent of p.
theorem continuations (n : Nat) :
    (∀ p, ways n (some p) 1 = 4^n) ∧
    (∀ p, ways n (some p) 0 = 4^n * (n+1)) := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨h1, h0⟩ := ih
    have h2 (d : Digit) := over n (some d) 2 (by decide)
    have h3 (d : Digit) := over n (some d) 3 (by decide)
    constructor <;> intro p <;> rw [step] <;> cases p <;>
      simp [sum3, incoming, hit, value, h1, h0, h2, h3, Nat.pow_succ,
        Nat.mul_assoc, Nat.mul_add, Nat.add_mul] <;>
      try rw [Nat.mul_left_comm (4^n) 4 n]
    all_goals omega

-- Without a predecessor there are six safe and three hitting first rows.
theorem closedForm (n : Nat) : count (n+1) = 4^n * (6*(n+1)+3) := by
  have start : count (n+1) = ways (n+1) none 0 := by
    simp only [count, ways, Nat.zero_add]
  obtain ⟨h1, h0⟩ := continuations n
  rw [start, step]
  simp [sum3, incoming, hit, value, h1, h0, Nat.mul_add, Nat.add_mul,
    Nat.mul_assoc]
  rw [Nat.mul_left_comm (4^n) 6 n]
  omega

theorem positiveRows (n : Nat) (h : 0 < n) :
    count n = 4^(n-1) * (6*n+3) := by
  cases n with
  | zero => omega
  | succ k => exact closedForm k

-- Check the two cases of the path argument directly on the grid model.
def exactHits (n k : Nat) : Nat :=
  sumGrids n fun g => if hits none g = k then 1 else 0

theorem sumGrids_add (n : Nat) (f g : Grid n → Nat) :
    sumGrids n (fun grid => f grid + g grid) = sumGrids n f + sumGrids n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumGrids, ih, sum3]
    omega

theorem partition (n : Nat) :
    count n = exactHits n 0 + exactHits n 1 := by
  unfold count exactHits
  rw [← sumGrids_add]
  apply congrArg (sumGrids n)
  funext g
  match hits none g with
  | 0 => rfl
  | 1 => rfl
  | _+2 => rfl

-- Pretend a prefix has consumed the one available hit. A grid can now
-- extend it only if none of its own edges is a hit.
theorem zeroHits (n : Nat) : exactHits (n+1) 0 = 4^n * 6 := by
  have start : exactHits (n+1) 0 = ways (n+1) none 1 := by
    unfold exactHits ways
    apply congrArg (sumGrids (n+1))
    funext g
    have same : 1 + hits none g ≤ 1 ↔ hits none g = 0 := by omega
    simp only [same]
  have h1 := (continuations n).1
  have h2 (d : Digit) := over n (some d) 2 (by decide)
  rw [start, step]
  simp [sum3, incoming, hit, value, h1, h2]
  omega

theorem oneHit (n : Nat) : exactHits (n+1) 1 = 4^n * (6*n+3) := by
  have h := partition (n+1)
  rw [closedForm, zeroHits, Nat.mul_add 6 n 1, Nat.mul_one] at h
  simp only [Nat.mul_add] at h ⊢
  omega

-- Coefficient form of the conjectured generating function.
-- The constant term is omitted (OEIS starts at row count 1).
-- (1 - 8x + 16x²) A(x) = 9x - 12x².
theorem initials : count 1 = 9 ∧ count 2 = 60 := by
  rw [closedForm 0, closedForm 1]
  decide

theorem recurrence (k : Nat) :
    count (k+3) + 16 * count (k+1) = 8 * count (k+2) := by
  rw [closedForm (k+2), closedForm k, closedForm (k+1)]
  simp only [Nat.pow_succ, Nat.add_mul, Nat.mul_add, Nat.mul_one,
    Nat.mul_assoc, Nat.mul_left_comm (4^k) 4, Nat.mul_left_comm (4^k) 6,
    Nat.mul_left_comm (4^k) 16, Nat.mul_left_comm (4^k) 24,
    Nat.mul_left_comm (4^k) 96]
  omega

-- Coefficients of A start at degree one. In particular, the empty grid
-- contributes nothing to the series even though count 0 = 1.
def coefficient : Nat → Int
  | 0 => 0
  | n+1 => ↑(count (n+1))

def shifted (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => f i

-- Multiplication by x is a shift with zero padding.
def denominatorTimes (f : Nat → Int) (i : Nat) : Int :=
  f i - 8 * shifted f i + 16 * shifted (shifted f) i

def numerator : Nat → Int
  | 1 => 9
  | 2 => -12
  | _ => 0

theorem generatingCoefficients (i : Nat) :
    denominatorTimes coefficient i = numerator i := by
  obtain ⟨h1, h2⟩ := initials
  match i with
  | 0 => rfl
  | 1 => simp only [denominatorTimes, shifted, coefficient, numerator, h1]; decide
  | 2 => simp only [denominatorTimes, shifted, coefficient, numerator, h1, h2]; decide
  | k+3 =>
    have h := recurrence k
    change (↑(count (k+3)) : Int) - 8 * ↑(count (k+2)) + 16 * ↑(count (k+1)) = 0
    omega

end A268965

#print axioms A268965.positiveRows
#print axioms A268965.recurrence
#print axioms A268965.generatingCoefficients
#print axioms A268965.partition
#print axioms A268965.zeroHits
#print axioms A268965.oneHit
