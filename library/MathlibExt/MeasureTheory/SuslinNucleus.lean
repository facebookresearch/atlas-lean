/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Sigma.Basic

/-! # Suslin schemes and their nuclei -/

@[expose] public section

namespace SuslinNucleus

/-- **Finite words for Suslin schemes.** A word consists of a positive length $n$ and $n$
positive integers. Index $i$ in `Fin n` represents position $i+1$.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press, 1978 (republished by Athena Scientific, 1996),
<https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.1, Definitions 7.14 and 7.15,
Equation (69), p. 157 (not read; unverified). -/
abbrev Word := Σ n : ℕ+, Fin n.val → ℕ+

/-- **Branches of a Suslin scheme.** A branch is an infinite sequence of positive integers
indexed by the positive integers.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press, 1978 (republished by Athena Scientific, 1996),
<https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.1, Definitions 7.14 and 7.15,
Equation (69), p. 157 (not read; unverified). -/
abbrev Branch := ℕ+ → ℕ+

/-- **Prefix of a branch.** A word $s$ of length $n$ is a prefix of $z$ when its entries
agree with $z$ at positions $1$ through $n$.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press, 1978 (republished by Athena Scientific, 1996),
<https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.1, Definitions 7.14 and 7.15,
Equation (69), p. 157 (not read; unverified). -/
def IsPrefix (s : Word) (z : Branch) : Prop := ∀ i, s.2 i = z i.val.succPNat

/-- **Initial word of a branch.** For a branch $z$ and $n \ge 1$, take the first $n$ entries
of $z$ in order.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press, 1978 (republished by Athena Scientific, 1996),
<https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.1, Definitions 7.14 and 7.15,
Equation (69), p. 157 (not read; unverified). -/
def initial (z : Branch) (n : ℕ+) : Word := ⟨n, fun i => z i.val.succPNat⟩

variable {X : Type*}

/-- **Suslin scheme.** A scheme for a collection $\mathcal P$ of subsets of $X$ assigns a
member of $\mathcal P$ to each nonempty finite word of positive integers.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press, 1978 (republished by Athena Scientific, 1996),
<https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.1, Definitions 7.14 and 7.15,
Equation (69), p. 157 (not read; unverified). -/
abbrev Scheme (P : Set (Set X)) := Word → P

/-- **Nucleus of a Suslin scheme.** For a scheme $S$ on a nonempty collection $\mathcal P$
of subsets of $X$, take the union over all infinite sequences $z$ of positive integers of
the intersection of $S(s)$ over all nonempty finite prefixes $s$ of $z$.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press, 1978 (republished by Athena Scientific, 1996),
<https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.1, Definitions 7.14 and 7.15,
Equation (69), p. 157 (not read; unverified). -/
def nucleus {P : Set (Set X)} (S : Scheme P) : Set X :=
  ⋃ z : Branch, ⋂ s : {w : Word // IsPrefix w z}, (S s.val).val

/-- **The Suslin operation.** For a collection $\mathcal P$ of subsets of $X$,
$\mathcal S(\mathcal P)$ is the collection of nuclei of all schemes for $\mathcal P$.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press, 1978 (republished by Athena Scientific, 1996),
<https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.1, Definitions 7.14 and 7.15,
Equation (69), p. 157 (not read; unverified). -/
def family (P : Set (Set X)) : Set (Set X) := Set.range (nucleus (P := P))

/-- **Suslin nuclei by prefix length.** For a nonempty collection $\mathcal P$ of subsets of
$X$, schemes exist and take their values in $\mathcal P$. A word is a prefix of a branch
exactly when it is the initial word of its length. For every scheme $S$,

$$N(S) = \bigcup_z \bigcap_{n\ge 1} S(z_1,\ldots,z_n),$$

where $z$ ranges over all branches. A set belongs to $\mathcal S(\mathcal P)$ exactly when it
is such a nucleus.

Source: D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*,
Academic Press, 1978 (republished by Athena Scientific, 1996),
<https://web.mit.edu/dimitrib/www/soc.html>: Section 7.6.1, Definitions 7.14 and 7.15,
Equation (69), p. 157 (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (Set.iUnion_congr, Set.iInter_congr_of_surjective,
Set.mem_range)][mathlib-v4-36-0] (not read; unverified). -/
theorem rules (P : Set (Set X)) (hP : P.Nonempty) :
    Nonempty (Scheme P) ∧
    (∀ s : Word, ∀ z : Branch, IsPrefix s z ↔ s = initial z s.1) ∧
    (∀ S : Scheme P, (∀ s, (S s).val ∈ P) ∧
      nucleus S = ⋃ z : Branch, ⋂ n : ℕ+, (S (initial z n)).val) ∧
    ∀ A : Set X, A ∈ family P ↔ ∃ S : Scheme P, A = nucleus S := by
  have pref (s : Word) (z : Branch) : IsPrefix s z ↔ s = initial z s.1 := by
    rcases s with ⟨n, f⟩
    simp [IsPrefix, initial, funext_iff]
  obtain ⟨B, hB⟩ := hP
  refine ⟨⟨fun _ => ⟨B, hB⟩⟩, pref, ?_, fun A => by simp [family, eq_comm]⟩
  intro S
  refine ⟨fun s => (S s).property, Set.iUnion_congr fun z => ?_⟩
  refine Set.iInter_congr_of_surjective (fun s => s.val.1) ?_ ?_
  · exact fun n => ⟨⟨initial z n, fun _ => rfl⟩, rfl⟩
  · rintro ⟨s, hs⟩
    exact congrArg (fun w => (S w).val) ((pref s z).mp hs).symm

end SuslinNucleus
