import Mathlib
import Erdos848.Maximization

/-!
# Numeric constants for the counting step (route A: the pinned caps `Ks`, `Js`)

Kernel-checked upper bounds for the two prime sums behind the caps
`Ks = 51759` and `Js = 15266` of `Maximization.lean`:

* `k = ∑_{q prime, q ≥ 7} q⁻²`, bounded by the primes up to `Tnum = 10^4` plus the tail `1 / Tnum`;
* `d = ∑_{p prime, p ≡ 1 (mod 4), p ≥ 13} p⁻²`, bounded by the primes up to `Tnum` plus the
  tail `1 / (16 * 2499)`.

The lists are primality-free: the primes up to 97 are written out, and above 97 the
lists keep the `n ≤ 10^4` coprime to `P97`, the product of the primes up to 97. Every
prime in range is in its list (proved in a later file); that the lists contain nothing
else is not needed. Sums are of `⌈10^12 / n^2⌉` in `ℕ`.

No `native_decide`: the two sums are checked by the kernel (`decide +kernel`).
-/

namespace Erdos848

/-- The product of the 25 primes up to 97. -/
def P97 : ℕ := 2305567963945518424753102147331756070

/-- `P97` is the product of the primes up to 97. -/
theorem P97_eq : P97 = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47
    * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 := by decide

/-- The cutoff for the kernel-checked sums. -/
def Tnum : ℕ := 10000

/-- Contains every prime `7 ≤ q ≤ Tnum`. -/
def kList : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] ++
    (List.range (Tnum + 1)).filter (fun n => Nat.ble 101 n && Nat.gcd n P97 == 1)

/-- Contains every prime `p ≡ 1 (mod 4)` with `13 ≤ p ≤ Tnum`. -/
def dList : List ℕ :=
  [13, 17, 29, 37, 41, 53, 61, 73, 89, 97] ++
    (List.range (Tnum + 1)).filter
      (fun n => Nat.ble 101 n && n % 4 == 1 && Nat.gcd n P97 == 1)

/-- `⌈10^12 / n^2⌉`. -/
def ceilScaled (n : ℕ) : ℕ := (10 ^ 12 + n * n - 1) / (n * n)

/-- `kList` has 1226 entries (the primes from 7 to 9973). -/
theorem kList_length : kList.length = 1226 := by decide +kernel

/-- `dList` has 608 entries. -/
theorem dList_length : dList.length = 608 := by decide +kernel

/-- `∑_{n ∈ kList} ⌈10^12 / n^2⌉ = 51126493835`, so `∑ 1/q² ≤ 0.051126493835` over the
    primes `7 ≤ q ≤ 10^4`. -/
theorem kList_sum : (kList.map ceilScaled).sum = 51126493835 := by decide +kernel

/-- `∑_{n ∈ dList} ⌈10^12 / n^2⌉ = 13808895655`, so `∑ 1/p² ≤ 0.013808895655` over the
    primes `p ≡ 1 (mod 4)`, `13 ≤ p ≤ 10^4`. -/
theorem dList_sum : (dList.map ceilScaled).sum = 13808895655 := by decide +kernel

end Erdos848
