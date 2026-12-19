# erdos848-lean

[![Lean build and axiom audit](https://github.com/Paulee314/erdos848-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/Paulee314/erdos848-lean/actions/workflows/lean.yml)

Lean 4 formalization of the **1/50 stability theorem for Erdős Problem #848**.
The main theorem is proved and checked by Lean's kernel.

## Attribution

Erdős Problem #848 itself was proved for all N by **A. C. Li**
([crabsatellite/erdos-848-squarefree-product](https://github.com/crabsatellite/erdos-848-squarefree-product)).
This repository does **not** formalize Li's proof. It formalizes the stability
refinement from the accompanying note: see
[Paulee314/erdos848](https://github.com/Paulee314/erdos848) (the paper,
verification bundle, and certificates; DOI
[10.5281/zenodo.25410403](https://doi.org/10.5281/zenodo.25410403)).

## Independent work on the same threshold

The 1/50 threshold and the two extremal constructions were also obtained
independently by **L. Culpitt**
([MeaCulpitt/Erdos-848](https://github.com/MeaCulpitt/Erdos-848)). That repository
became public on 1 November 2026, a few hours before the first public version of the
accompanying note, and states a stronger explicit form (at most N/50 + 30·N^0.81
elements for every N, plus a structure theorem; not refereed). The author of this
repository learned of that work only in December 2026; neither work used the other.
Its Lean files cover the constructions and the finite certificate. This repository
formalizes the full upper bound in the ε form.

## Status

**The main theorem is proved**: `erdos_848.variants.stability` in
`Erdos848/Stability.lean`.

```lean
theorem erdos_848.variants.stability (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ, A ⊆ Finset.range N →
      (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) →
      ¬ (∀ a ∈ A, a % 25 = 7) → ¬ (∀ a ∈ A, a % 25 = 18) →
      (A.card : ℝ) ≤ (1 / 50 + ε) * N
```

In words: for every ε > 0 and all large N, a set A ⊆ {0, …, N − 1} with ab + 1 never
squarefree for a, b ∈ A (including a = b), and contained in neither residue class
7 (mod 25) nor 18 (mod 25), has at most (1/50 + ε)N elements.

What is checked:

- No `sorry`, no `native_decide`, no added axioms. `#print axioms` on the main theorem
  gives exactly `[propext, Classical.choice, Quot.sound]`.
- CI builds the project, audits the axioms of every theorem in the `Erdos848` and
  `erdos_848` namespaces, and fails unless `erdos_848.variants.stability` is among
  them. `StatementCheck.lean` prints the axioms of the main theorem.

What this does and does not cover:

- It is the upper bound of the paper's main theorem, in the ε form. No explicit N₀ is
  claimed.
- Sharpness is proved separately in `Erdos848/Sharpness.lean`: the constructions
  {7, 93} and {57, 43} mod 100 are admissible, lie in neither extremal class, and have
  at least N/50 − 2 elements below N (`twoClass_7_93`, `twoClass_57_43`), so for every
  ε > 0 and large N some admissible set in neither class has at least (1/50 − ε)N
  elements (`Erdos848.sharpness`). That these are the only two class pairs attaining
  the maximum is the finite statement in `LocalFacts.lean` and `Maximization.lean`.
- The statement uses `Finset.range N` = {0, …, N − 1}; the paper uses {1, …, N}. The
  difference is harmless, since 0 is never in such a set (0·0 + 1 = 1 is squarefree).
- The proof has not yet had an independent review beyond the kernel check.

How the proof differs from the paper: the paper bounds the two sieve densities by
Euler products (K₂′ ≈ 0.0501139, J′ ≈ 0.0142450). Here they are bounded by elementary
union bounds over primes and prime pairs, giving the weaker caps 0.051759 and 0.015266,
which still satisfy the binding inequality 72·51759 + 828·15266 = 16,366,896 <
18,000,000. The prime sums are certified by kernel-checked integer sums up to 10⁴ plus
telescoping tails, and the error terms use only π′(N) ≤ 4^m + N/m (from
`primorial_le_four_pow`). The type framework mod 900 and the maximization over the 439
valid pairs of closed signature sets are the paper's.

Files, in dependency order:

- `Basic.lean`: definitions (`IsAdmissible`, `typeOf`, `Glued`).
- `Generated.lean`, `Closure.lean`, `Maximization.lean`: the finite core. The 64
  Galois-closed signature sets, closure under intersection, the 439 valid pairs, and
  the maximization: the scaled objective is at most 18,000,000 (the 1/50 bound),
  attained by exactly two pairs, with the runner-up at 16,366,896.
- `LocalFacts.lean`: the local facts F1 to F3 of the paper (finite checks mod 4, 9, 25;
  no prime p ≡ 3 (mod 4) divides n² + 1; at most two roots of x² ≡ −1 mod p and p²;
  gluing depends only on types mod 900).
- `Events.lean`: the sieve events `Pev`, `Dev` and the local facts in the form the
  counting uses.
- `Counting.lean`: counting in residue classes (one class mod 900q² for the P event,
  at most two mod 900p² for the D event).
- `Numeric.lean`, `NumericBounds.lean`: the prime-sum bounds `kB`, `dB` and the two
  numeric cap inequalities.
- `Caps.lean`: the two caps `kcap` and `jcap`.
- `PerType.lean`: per-type bounds and the weighted count over the types present.
- `Asymptotic.lean`: `primeCounting'_le` and the ε, N₀ bookkeeping.
- `FiniteChecks.lean`, `Bridge.lean`: signatures, the link between the bitmask data
  and signature sets, and `weighted_le` (the weighted count is at most 18).
- `Stability.lean`: `card_le_main` and the main theorem.
- `Sharpness.lean`: the two extremal constructions and `sharpness` (independent of
  the files above except `Events.lean`).

`StatementCheck.lean` (not part of the library) restates the theorem and prints its
axioms.

## Build

Toolchain pinned by `lean-toolchain` (Lean 4.30.0-rc2; Mathlib at the rev in
`lake-manifest.json`):

```sh
lake exe cache get
lake build
```

## License

Apache License 2.0 (see `LICENSE`).
