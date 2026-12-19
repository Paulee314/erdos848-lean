import Erdos848.Maximization
import Erdos848.LocalFacts

/-!
# Finite checks for the bridge from type sets to `validPairs`

Kernel `decide` facts used to connect the bitmask data of `Generated.lean` /
`Closure.lean` to signature sets: the atom masks encode the signature relation
bit by bit, every polar is one of the 64 listed masks (atoms and `FULL` are listed;
`masks_inter` closes them under intersection), `validPairs` lists every closed pair
with `Q ⊆ R(P)`, `R(P) ≠ ∅`, `R(Q) ≠ ∅`, and each signature has 23 types outside `C`.
-/

set_option maxRecDepth 100000

namespace Erdos848

/-- Signature index `(n mod 4) * 9 + (n mod 9)`, matching `sigA`, `sigB`. -/
def sigIdx (n : ℕ) : ℕ := (n % 4) * 9 + n % 9

/-- The relation `R` on signature indices (the test inside `atomMask`). -/
def relB (i j : ℕ) : Bool :=
  (sigA i * sigA j + 1) % 4 == 0 || (sigB i * sigB j + 1) % 9 == 0

/-- The generated atom masks encode `relB`, bit by bit. -/
theorem atomsR_testBit_check :
    (List.range 36).all (fun i => (List.range 36).all (fun j =>
      (atomsR.getD i 0).testBit j == relB i j)) = true := by decide +kernel

/-- There are 36 atom masks. -/
theorem atomsR_length : atomsR.length = 36 := by decide

/-- Every atom mask is one of the 64 closed masks. -/
theorem atomsR_mem_check : atomsR.all (fun m => closedMasks.contains m) = true := by
  decide +kernel

/-- The full mask is one of the 64 closed masks. -/
theorem FULL_mem_check : closedMasks.contains FULL = true := by decide +kernel

/-- `validPairs` lists every pair of closed masks with `Q ⊆ R(P)`, `R(P) ≠ ∅`, `R(Q) ≠ ∅`. -/
theorem validPairs_complete :
    closedMasks.all (fun P => closedMasks.all (fun Q =>
      !((Q &&& polar P atomsR) == Q && polar P atomsR != 0 && polar Q atomsR != 0)
        || validPairs.contains (P, Q))) = true := by decide +kernel

/-- Each signature has exactly 23 types outside `C`. -/
theorem nonC_fiber_check :
    (List.range 36).all (fun i =>
      ((List.range 900).filter (fun t =>
        t % 25 != 7 && t % 25 != 18 && sigIdx t == i)).length == 23) = true := by
  decide +kernel

end Erdos848
