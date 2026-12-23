/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.Logic.Equiv.Bool
import MathlibExt.GraphTheory.ConfigurationPairing

/-!
# Convergence of the independence ratio of random regular graphs (Abért, Question 18)

Bollobás asked, as Question 18 of Abért's problem list, whether the independence ratio of a
uniformly random `d`-regular graph on `n` vertices tends to a limit as `n` grows.

The theorem `independenceRatioConverges_holds` answers the question: for every `d ≥ 1` the
independence ratio converges in probability to a constant that depends only on `d`, along the `n`
for which there are `d`-regular graphs on `n` points.
-/

namespace MathlibExt.Combinatorics.RandomRegularIndependenceRatioAMR11Problem0018Wanted

@[expose] public section

/-!
Source: M. Abért, Some questions (2010), Question 18 (B. Bollobás).
UnsolvedMath record UM-01200018 (`AMR-011-0018`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The random `d`-regular graph on `n` vertices is uniform over the `d`-regular simple graphs on `Fin
n` (Bayati–Gamarnik–Tetali's `G(N, r)`); the independence ratio is `α(G)/n` with `α =
SimpleGraph.indepNum`; 'a limit' is convergence in probability to a constant, as in the record and
the resolving paper (`w.h.p.`). The deviation probability is `0` for the `n` with no `d`-regular
graph (`n d` odd or `n ≤ d`), so the limit is effectively taken over the `n` where the model exists,
as in the paper. `d ≥ 1`: Abért's question fixes no range of `d`, and Bayati–Gamarnik–Tetali's
Theorem 3 covers every `r ∈ ℤ₊`.
-/

open Filter Topology

open scoped Classical in
/-- **Regular simple graphs on a labelled vertex set.** For natural numbers $n$ and $d$, the
finite set of all $d$-regular simple graphs on the vertex set $\{0, \dots, n - 1\}$; the uniformly
random $d$-regular graph on $n$ vertices is uniform on this set. It is empty when $nd$ is odd or
$1 \le n \le d$. -/
noncomputable def regularGraphs (n d : ℕ) : Finset (SimpleGraph (Fin n)) :=
  Finset.univ.filter fun G => G.IsRegularOfDegree d

open scoped Classical in
/-- **Deviation probability of the independence ratio of a random regular graph.** For natural
numbers $n$ and $d$ and real numbers $c$ and $\varepsilon$, the probability that the independence
ratio $\alpha(G)/n$ of a uniformly random $d$-regular simple graph $G$ on the vertex set
$\{0, \dots, n - 1\}$ differs from $c$ by more than $\varepsilon$, where $\alpha(G)$ is the
independence number of $G$: the number of $d$-regular simple graphs $G$ on this vertex set with
$|\alpha(G)/n - c| > \varepsilon$ divided by the number of all $d$-regular simple graphs on it,
or $0$ when there is no $d$-regular simple graph on it. For $n = 0$ the ratio $\alpha(G)/n$ is
read as $0$. -/
noncomputable def ratioDeviationProb (n d : ℕ) (c ε : ℝ) : ℝ :=
  ((regularGraphs n d).filter fun G => ε < |(G.indepNum : ℝ) / n - c|).card /
    (regularGraphs n d).card

/-- **Bollobás's question on the independence ratio of random regular graphs.** The statement
that for every integer $d \ge 1$ there is a real number $c$ such that, for every $\varepsilon > 0$,
the probability that the independence ratio $\alpha(G)/n$ of a uniformly random $d$-regular simple
graph $G$ on the vertex set $\{0, \dots, n - 1\}$ differs from $c$ by more than $\varepsilon$
tends to $0$ as $n \to \infty$. Here $\alpha(G)$ is the independence number of $G$, the largest
size of an independent set of vertices, and the probability is taken to be $0$ for the $n$ with
no $d$-regular simple graph on $n$ vertices.

The question whether this holds is due to Bollobás and is Question 18 in Abért's list of problems.
-/
def independenceRatioConverges : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => ratioDeviationProb n d c ε) atTop (𝓝 0)

end

open Filter Finset Equiv Topology
open Sum (inl inr)
open scoped BigOperators

/-! ### Pairings of half-edges and their independent sets

A permutation `f` of a type `H` of half-edges with `f (f h) = h` for all `h` is read as a partial
pairing: it pairs `h` with `f h`, and its fixed points are the unpaired half-edges. A map
`v : H → V` attaches the half-edges to vertices. -/

section Pairings

variable {V H : Type*}

/-- No pair of `f` has both its ends in the vertex set `S`. -/
private def Indep (v : H → V) (f : Perm H) (S : Finset V) : Prop :=
  ∀ h, f h ≠ h → ¬(v h ∈ S ∧ v (f h) ∈ S)

open scoped Classical in
/-- The largest size of a vertex set that contains no pair of `f`. -/
private noncomputable def indepMax [Fintype V] (v : H → V) (f : Perm H) : ℕ :=
  (univ.filter (Indep v f)).sup Finset.card

open scoped Classical in
/-- The indicator that the vertex of `x` lies in every largest set that contains no pair of
`f`. -/
private noncomputable def core [Fintype V] (v : H → V) (f : Perm H) (x : H) : ℝ :=
  if ∀ S, Indep v f S → S.card = indepMax v f → v x ∈ S then 1 else 0

private lemma indep_conj (v : H → V) (f σ : Perm H) (S : Finset V) :
    Indep v (σ * f * σ⁻¹) S ↔ Indep (v ∘ σ) f S := by
  constructor
  · intro h k hk
    simpa using h (σ k) (by simpa using hk)
  · intro h k hk
    obtain ⟨l, rfl⟩ := σ.surjective k
    simpa using h l (by simpa using hk)

private lemma indep_comp_of_fix {v : H → V} {f ρ : Perm H}
    (hρ : ∀ h, f h ≠ h → ρ h = h ∧ ρ (f h) = f h) (S : Finset V) :
    Indep (v ∘ ρ) f S ↔ Indep v f S := by
  refine forall_congr' fun h ↦ ?_
  by_cases hh : f h = h
  · simp [hh]
  · simp [(hρ h hh).1, (hρ h hh).2]

private lemma indep_mul_swap [DecidableEq H] {v : H → V} {f : Perm H} {x y : H} (hxy : x ≠ y)
    (hx : f x = x) (hy : f y = y) (S : Finset V) :
    Indep v (f * swap x y) S ↔ Indep v f S ∧ ¬(v x ∈ S ∧ v y ∈ S) := by
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have h1 : k ≠ x := by rintro rfl; exact hk hx
      have h2 : k ≠ y := by rintro rfl; exact hk hy
      simpa [swap_apply_of_ne_of_ne h1 h2] using h k (by simpa [swap_apply_of_ne_of_ne h1 h2])
    · simpa [hy] using h x (by simpa [hy] using hxy.symm)
  · rintro ⟨h, h'⟩ k hk
    by_cases h1 : k = x
    · subst h1; simpa [hy] using h'
    by_cases h2 : k = y
    · subst h2; simpa [hx, and_comm] using h'
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2] at hk ⊢
    exact h k hk

private lemma indep_equiv {V' H' : Type*} (eV : V ≃ V') (eH : H ≃ H') {v : H → V} {v' : H' → V'}
    (hv : ∀ h, v' (eH h) = eV (v h)) {f : Perm H} {S : Finset V} (hS : Indep v f S) :
    Indep v' (eH.permCongr f) (S.map eV.toEmbedding) := by
  intro k hk
  obtain ⟨h, rfl⟩ := eH.surjective k
  have := hS h (by simpa using hk)
  simpa [hv] using this

variable [Fintype V]

private lemma Indep.card_le {v : H → V} {f : Perm H} {S : Finset V} (hS : Indep v f S) :
    S.card ≤ indepMax v f := by
  classical
  exact Finset.le_sup (f := Finset.card) (by simpa using hS)

private lemma exists_indep (v : H → V) (f : Perm H) :
    ∃ S, Indep v f S ∧ S.card = indepMax v f := by
  classical
  obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_sup (univ.filter (Indep v f))
    ⟨∅, by simp [Indep]⟩ Finset.card
  exact ⟨S, by simpa using hS, h.symm⟩

private lemma indepMax_le (v : H → V) (f : Perm H) : indepMax v f ≤ Fintype.card V := by
  obtain ⟨S, -, h⟩ := exists_indep v f
  exact h ▸ S.card_le_univ

private lemma indepMax_le_of_imp {W K : Type*} [Fintype W] {v : H → V} {f : Perm H} {w : K → W}
    {g : Perm K} (h : ∀ S, Indep v f S → ∃ T, Indep w g T ∧ S.card ≤ T.card) :
    indepMax v f ≤ indepMax w g := by
  obtain ⟨S, hS, hc⟩ := exists_indep v f
  obtain ⟨T, hT, hST⟩ := h S hS
  exact hc ▸ hST.trans hT.card_le

private lemma core_eq_one {v : H → V} {f : Perm H} {x : H}
    (h : ∀ S, Indep v f S → S.card = indepMax v f → v x ∈ S) : core v f x = 1 := by
  unfold core; exact ite_eq_left h

private lemma core_eq_zero {v : H → V} {f : Perm H} {x : H}
    (h : ¬∀ S, Indep v f S → S.card = indepMax v f → v x ∈ S) : core v f x = 0 := by
  unfold core; exact ite_eq_right h

private lemma core_nonneg (v : H → V) (f : Perm H) (x : H) : 0 ≤ core v f x := by
  unfold core; split_ifs <;> norm_num

private lemma core_le_one (v : H → V) (f : Perm H) (x : H) : core v f x ≤ 1 := by
  unfold core; split_ifs <;> norm_num

private lemma core_mul_self (v : H → V) (f : Perm H) (x : H) :
    core v f x * core v f x = core v f x := by
  unfold core; split_ifs <;> norm_num

private lemma indepMax_conj (v : H → V) (f σ : Perm H) :
    indepMax v (σ * f * σ⁻¹) = indepMax (v ∘ σ) f := by
  unfold indepMax
  congr 1
  ext S
  simp [indep_conj]

private lemma indepMax_comp_of_fix {v : H → V} {f ρ : Perm H}
    (hρ : ∀ h, f h ≠ h → ρ h = h ∧ ρ (f h) = f h) : indepMax (v ∘ ρ) f = indepMax v f := by
  unfold indepMax
  congr 1
  ext S
  simp [indep_comp_of_fix hρ]

private lemma core_comp_of_fix {v : H → V} {f ρ : Perm H}
    (hρ : ∀ h, f h ≠ h → ρ h = h ∧ ρ (f h) = f h) (x : H) :
    core (v ∘ ρ) f x = core v f (ρ x) := by
  have h : (∀ S, Indep (v ∘ ρ) f S → S.card = indepMax (v ∘ ρ) f → (v ∘ ρ) x ∈ S) ↔
      ∀ S, Indep v f S → S.card = indepMax v f → v (ρ x) ∈ S := by
    simp [indep_comp_of_fix hρ, indepMax_comp_of_fix hρ]
  by_cases h' : ∀ S, Indep v f S → S.card = indepMax v f → v (ρ x) ∈ S
  · rw [core_eq_one h', core_eq_one (h.2 h')]
  · rw [core_eq_zero h', core_eq_zero (h.not.2 h')]

private lemma indepMax_equiv {V' H' : Type*} [Fintype V'] (eV : V ≃ V') (eH : H ≃ H')
    {v : H → V} {v' : H' → V'} (hv : ∀ h, v' (eH h) = eV (v h)) (f : Perm H) :
    indepMax v' (eH.permCongr f) = indepMax v f := by
  refine le_antisymm (indepMax_le_of_imp fun S hS ↦ ⟨S.map eV.symm.toEmbedding, ?_, by simp⟩)
    (indepMax_le_of_imp fun S hS ↦ ⟨S.map eV.toEmbedding, indep_equiv eV eH hv hS, by simp⟩)
  have := indep_equiv eV.symm eH.symm (v := v') (v' := v)
    (fun h ↦ by rw [eq_symm_apply, ← hv, apply_symm_apply]) hS
  have h2 : eH.symm.permCongr (eH.permCongr f) = f := by ext; simp
  rwa [h2] at this

variable [DecidableEq H]

/-- Adding the pair `{x, y}` to `f` lowers `indepMax` by one if the vertices of `x` and `y` both
lie in every largest set, and does not change it otherwise. -/
private lemma indepMax_mul_swap {v : H → V} {f : Perm H} {x y : H} (hxy : x ≠ y) (hx : f x = x)
    (hy : f y = y) :
    (indepMax v (f * swap x y) : ℝ) = indepMax v f - core v f x * core v f y := by
  classical
  have hle : indepMax v (f * swap x y) ≤ indepMax v f :=
    indepMax_le_of_imp fun S hS ↦ ⟨S, ((indep_mul_swap hxy hx hy S).1 hS).1, le_rfl⟩
  by_cases h1 : ∀ S, Indep v f S → S.card = indepMax v f → v x ∈ S
  · by_cases h2 : ∀ S, Indep v f S → S.card = indepMax v f → v y ∈ S
    · have hlt : indepMax v (f * swap x y) ≠ indepMax v f := by
        intro he
        obtain ⟨S, hS, hc⟩ := exists_indep v (f * swap x y)
        obtain ⟨hS1, hS2⟩ := (indep_mul_swap hxy hx hy S).1 hS
        exact hS2 ⟨h1 S hS1 (hc.trans he), h2 S hS1 (hc.trans he)⟩
      have hge : indepMax v f ≤ indepMax v (f * swap x y) + 1 := by
        obtain ⟨S, hS, hc⟩ := exists_indep v f
        have hSx : Indep v (f * swap x y) (S.erase (v x)) := by
          refine (indep_mul_swap hxy hx hy _).2 ⟨fun k hk hk' ↦ hS k hk ?_, by simp⟩
          exact ⟨mem_of_mem_erase hk'.1, mem_of_mem_erase hk'.2⟩
        have := hSx.card_le
        rw [card_erase_of_mem (h1 S hS hc)] at this
        omega
      have : (indepMax v f : ℝ) = indepMax v (f * swap x y) + 1 := by
        exact_mod_cast (by omega : indepMax v f = indepMax v (f * swap x y) + 1)
      rw [core_eq_one h1, core_eq_one h2, this]
      ring
    · rw [core_eq_zero h2]
      push Not at h2
      obtain ⟨S, hS, hc, hyS⟩ := h2
      have := ((indep_mul_swap hxy hx hy S).2 ⟨hS, fun h ↦ hyS h.2⟩).card_le
      have : indepMax v (f * swap x y) = indepMax v f := by omega
      simp [this]
  · rw [core_eq_zero h1]
    push Not at h1
    obtain ⟨S, hS, hc, hxS⟩ := h1
    have := ((indep_mul_swap hxy hx hy S).2 ⟨hS, fun h ↦ hxS h.1⟩).card_le
    have : indepMax v (f * swap x y) = indepMax v f := by omega
    simp [this]

private lemma indepMax_le_comp_swap (v : H → V) (f : Perm H) (i j : H) :
    indepMax v f ≤ indepMax (v ∘ swap i j) f + 2 := by
  classical
  obtain ⟨S, hS, hc⟩ := exists_indep v f
  have key : ∀ h, v (swap i j h) ∈ S \ {v i, v j} → v h ∈ S := by
    intro h hh
    by_cases h1 : h = i
    · subst h1; simp at hh
    by_cases h2 : h = j
    · subst h2; simp at hh
    rw [swap_apply_of_ne_of_ne h1 h2] at hh
    exact (mem_sdiff.1 hh).1
  have hI : Indep (v ∘ swap i j) f (S \ {v i, v j}) :=
    fun h hh hh' ↦ hS h hh ⟨key h hh'.1, key _ hh'.2⟩
  have h1 := hI.card_le
  have h2 := le_card_sdiff ({v i, v j} : Finset V) S
  have h3 : #({v i, v j} : Finset V) ≤ 2 := card_le_two
  omega

/-- Exchanging the vertices of two half-edges changes `indepMax` by at most two. -/
private lemma abs_indepMax_comp_swap_sub_le (v : H → V) (f : Perm H) (i j : H) :
    |(indepMax (v ∘ swap i j) f : ℝ) - indepMax v f| ≤ 2 := by
  have h1 := indepMax_le_comp_swap v f i j
  have h2 := indepMax_le_comp_swap (v ∘ swap i j) f i j
  have h3 : (v ∘ swap i j) ∘ swap i j = v := by ext; simp
  rw [h3] at h2
  rw [abs_le]
  constructor
  · have : (indepMax v f : ℝ) ≤ indepMax (v ∘ swap i j) f + 2 := by exact_mod_cast h1
    linarith
  · have : (indepMax (v ∘ swap i j) f : ℝ) ≤ indepMax v f + 2 := by exact_mod_cast h2
    linarith

/-- Adding or deleting a pair keeps an involution an involution. -/
private lemma invol_mul_swap {f : Perm H} (hf : ∀ h, f (f h) = h) {x y : H}
    (hxy : f x = x ∧ f y = y ∨ f x = y) (h : H) : (f * swap x y) ((f * swap x y) h) = h := by
  have hcomm : f * swap x y = swap x y * f := by
    rw [mul_swap_eq_swap_mul]
    rcases hxy with ⟨hx, hy⟩ | hx
    · rw [hx, hy]
    · rw [hx, ← hx, hf, swap_comm]
  have : f * swap x y * (f * swap x y) = 1 := calc
    _ = swap x y * f * (f * swap x y) := by rw [← hcomm]
    _ = swap x y * (f * f) * swap x y := by simp only [mul_assoc]
    _ = 1 := by rw [show f * f = 1 from Equiv.ext hf, mul_one, swap_mul_self]
  exact Equiv.congr_fun this h

end Pairings

/-! ### Two blocks of half-edges -/

section Blocks

variable {V₁ V₂ H₁ H₂ : Type*}

/-- The vertex map of two disjoint blocks when the half-edges of each block are permuted. -/
private def blockMap (v₁ : H₁ → V₁) (v₂ : H₂ → V₂) (ω : Perm H₁ × Perm H₂) :
    H₁ ⊕ H₂ → V₁ ⊕ V₂ :=
  Sum.map (v₁ ∘ ω.1) (v₂ ∘ ω.2)

variable [Fintype V₁] [Fintype V₂] [Fintype H₁] [Fintype H₂] [DecidableEq H₁] [DecidableEq H₂]

/-- The mean of `indepMax` for a fixed partial pairing `f` of two blocks when the half-edges of
each block are permuted uniformly at random. -/
private noncomputable def blockMean (v₁ : H₁ → V₁) (v₂ : H₂ → V₂) (f : Perm (H₁ ⊕ H₂)) : ℝ :=
  𝔼 ω : Perm H₁ × Perm H₂, (indepMax (blockMap v₁ v₂ ω) f : ℝ)

private lemma blockMean_nonneg (v₁ : H₁ → V₁) (v₂ : H₂ → V₂) (f : Perm (H₁ ⊕ H₂)) :
    0 ≤ blockMean v₁ v₂ f :=
  expect_nonneg fun _ _ ↦ Nat.cast_nonneg _

private lemma blockMean_mul_swap (v₁ : H₁ → V₁) (v₂ : H₂ → V₂) {f : Perm (H₁ ⊕ H₂)}
    {x y : H₁ ⊕ H₂} (hxy : x ≠ y) (hx : f x = x) (hy : f y = y) :
    blockMean v₁ v₂ (f * swap x y) = blockMean v₁ v₂ f -
      𝔼 ω : Perm H₁ × Perm H₂, core (blockMap v₁ v₂ ω) f x * core (blockMap v₁ v₂ ω) f y := by
  unfold blockMean
  rw [← expect_sub_distrib]
  exact expect_congr rfl fun ω _ ↦ indepMax_mul_swap hxy hx hy

/-- The mean of the product of the indicators `core` at two unpaired half-edges, one in each
block, does not depend on the two half-edges. -/
private lemma expect_core_mul_core_eq (v₁ : H₁ → V₁) (v₂ : H₂ → V₂) {f : Perm (H₁ ⊕ H₂)}
    (hf : ∀ h, f (f h) = h) {x x' y y' : H₁ ⊕ H₂} (hx : f x = x) (hx' : f x' = x') (hy : f y = y)
    (hy' : f y' = y') (hxl : x.isLeft) (hxl' : x'.isLeft) (hyr : y.isRight) (hyr' : y'.isRight) :
    𝔼 ω : Perm H₁ × Perm H₂, core (blockMap v₁ v₂ ω) f x * core (blockMap v₁ v₂ ω) f y =
      𝔼 ω : Perm H₁ × Perm H₂, core (blockMap v₁ v₂ ω) f x' * core (blockMap v₁ v₂ ω) f y' := by
  obtain ⟨p, rfl⟩ := Sum.isLeft_iff.1 hxl
  obtain ⟨p', rfl⟩ := Sum.isLeft_iff.1 hxl'
  obtain ⟨q, rfl⟩ := Sum.isRight_iff.1 hyr
  obtain ⟨q', rfl⟩ := Sum.isRight_iff.1 hyr'
  set ρ : Perm (H₁ ⊕ H₂) := sumCongr (swap p p') (swap q q')
  have hρ1 : ∀ h, f h ≠ h → ρ h = h := by
    rintro (h | h) hh
    · have h1 : h ≠ p := by rintro rfl; exact hh hx
      have h2 : h ≠ p' := by rintro rfl; exact hh hx'
      simp [ρ, swap_apply_of_ne_of_ne h1 h2]
    · have h1 : h ≠ q := by rintro rfl; exact hh hy
      have h2 : h ≠ q' := by rintro rfl; exact hh hy'
      simp [ρ, swap_apply_of_ne_of_ne h1 h2]
  have hρ : ∀ h, f h ≠ h → ρ h = h ∧ ρ (f h) = f h := fun h hh ↦
    ⟨hρ1 h hh, hρ1 _ (by rw [hf]; exact hh.symm)⟩
  set e := (Equiv.mulRight (swap p p')).prodCongr (Equiv.mulRight (swap q q'))
  refine Fintype.expect_equiv e _ _ fun ω ↦ ?_
  have hmap : blockMap v₁ v₂ ω = blockMap v₁ v₂ (e ω) ∘ ρ := by
    funext h
    rcases h with h | h <;> simp [blockMap, ρ, e]
  rw [hmap, core_comp_of_fix hρ, core_comp_of_fix hρ]
  simp [ρ]

/-- A second moment bound for the proportion of the unpaired half-edges in `Q` whose vertices lie
in every largest set, given a lower bound `G` for the means after a pair inside `Q` is added. -/
private lemma expect_sq_core_le (v₁ : H₁ → V₁) (v₂ : H₂ → V₂) {f : Perm (H₁ ⊕ H₂)}
    {Q : Finset (H₁ ⊕ H₂)} {G : ℝ} (hQ : 2 ≤ #Q) (hfix : ∀ x ∈ Q, f x = x)
    (hG : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → G ≤ blockMean v₁ v₂ (f * swap x y)) :
    𝔼 ω : Perm H₁ × Perm H₂, ((∑ x ∈ Q, core (blockMap v₁ v₂ ω) f x) / #Q) ^ 2 ≤
      1 / #Q + (blockMean v₁ v₂ f - G) := by
  set J : Perm H₁ × Perm H₂ → H₁ ⊕ H₂ → ℝ := fun ω ↦ core (blockMap v₁ v₂ ω) f with hJ
  have hQ' : (2 : ℝ) ≤ #Q := by exact_mod_cast hQ
  have hoff : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 𝔼 ω, J ω x * J ω y ≤ blockMean v₁ v₂ f - G := by
    intro x hx y hy hxy
    have := hG x hx y hy hxy
    rw [blockMean_mul_swap v₁ v₂ hxy (hfix x hx) (hfix y hy)] at this
    linarith
  have hg : 0 ≤ blockMean v₁ v₂ f - G := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by omega : 1 < #Q)
    exact (expect_nonneg fun ω _ ↦ mul_nonneg (core_nonneg _ _ _) (core_nonneg _ _ _)).trans
      (hoff x hx y hy hxy)
  have hexp : 𝔼 ω, ((∑ x ∈ Q, J ω x) / #Q) ^ 2 =
      (∑ x ∈ Q, ∑ y ∈ Q, 𝔼 ω, J ω x * J ω y) / (#Q : ℝ) ^ 2 := by
    simp_rw [div_pow, sq (∑ x ∈ Q, _), sum_mul_sum]
    rw [← expect_div, expect_sum_comm]
    simp_rw [expect_sum_comm]
  have hrow : ∀ x ∈ Q, ∑ y ∈ Q, 𝔼 ω, J ω x * J ω y ≤ 1 + #Q * (blockMean v₁ v₂ f - G) := by
    intro x hx
    rw [← add_sum_erase Q _ hx]
    have h1 : 𝔼 ω, J ω x * J ω x ≤ 1 :=
      expect_le univ_nonempty fun ω _ ↦ by
        simp only [hJ, core_mul_self]; exact core_le_one _ _ _
    have h2 : ∑ y ∈ Q.erase x, 𝔼 ω, J ω x * J ω y ≤ ∑ y ∈ Q.erase x, (blockMean v₁ v₂ f - G) :=
      sum_le_sum fun y hy ↦ hoff x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
    have h3 : ∑ y ∈ Q.erase x, (blockMean v₁ v₂ f - G) ≤ #Q * (blockMean v₁ v₂ f - G) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset _ _)) hg
    linarith
  change 𝔼 ω, ((∑ x ∈ Q, J ω x) / #Q) ^ 2 ≤ _
  rw [hexp, div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ x ∈ Q, (1 + #Q * (blockMean v₁ v₂ f - G)) := sum_le_sum hrow
    _ = _ := by rw [sum_const, nsmul_eq_mul]; field_simp

/-- A lower bound for the mean after a pair joining the two blocks is added, given lower bounds
`G₁` and `G₂` for the means after a pair inside the first or the second block is added. -/
private lemma blockMean_cross_ge (v₁ : H₁ → V₁) (v₂ : H₂ → V₂) {f : Perm (H₁ ⊕ H₂)}
    (hf : ∀ h, f (f h) = h) {Q₁ Q₂ : Finset (H₁ ⊕ H₂)} (hQ₁ : ∀ x ∈ Q₁, f x = x ∧ x.isLeft)
    (hQ₂ : ∀ x ∈ Q₂, f x = x ∧ x.isRight) (h₁ : 2 ≤ #Q₁) (h₂ : 2 ≤ #Q₂) {G₁ G₂ : ℝ}
    (hG₁ : ∀ x ∈ Q₁, ∀ y ∈ Q₁, x ≠ y → G₁ ≤ blockMean v₁ v₂ (f * swap x y))
    (hG₂ : ∀ x ∈ Q₂, ∀ y ∈ Q₂, x ≠ y → G₂ ≤ blockMean v₁ v₂ (f * swap x y))
    {p q : H₁ ⊕ H₂} (hp : p ∈ Q₁) (hq : q ∈ Q₂) :
    (G₁ + G₂) / 2 - (1 / #Q₁ + 1 / #Q₂) / 2 ≤ blockMean v₁ v₂ (f * swap p q) := by
  set J : Perm H₁ × Perm H₂ → H₁ ⊕ H₂ → ℝ := fun ω ↦ core (blockMap v₁ v₂ ω) f
  set c : ℝ := 𝔼 ω, J ω p * J ω q
  have hm₁ : (2 : ℝ) ≤ #Q₁ := by exact_mod_cast h₁
  have hm₂ : (2 : ℝ) ≤ #Q₂ := by exact_mod_cast h₂
  have hX₁ := expect_sq_core_le v₁ v₂ h₁ (fun x hx ↦ (hQ₁ x hx).1) hG₁
  have hX₂ := expect_sq_core_le v₁ v₂ h₂ (fun x hx ↦ (hQ₂ x hx).1) hG₂
  have hcross : 𝔼 ω, ((∑ x ∈ Q₁, J ω x) / #Q₁) * ((∑ x ∈ Q₂, J ω x) / #Q₂) = c := by
    have h1 : ∀ x ∈ Q₁, ∀ y ∈ Q₂, 𝔼 ω, J ω x * J ω y = c := fun x hx y hy ↦
      expect_core_mul_core_eq v₁ v₂ hf (hQ₁ x hx).1 (hQ₁ p hp).1 (hQ₂ y hy).1 (hQ₂ q hq).1
        (hQ₁ x hx).2 (hQ₁ p hp).2 (hQ₂ y hy).2 (hQ₂ q hq).2
    simp_rw [div_mul_div_comm, sum_mul_sum]
    rw [← expect_div, expect_sum_comm]
    simp_rw [expect_sum_comm]
    rw [sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ h1 x hx y hy]
    simp only [sum_const, nsmul_eq_mul]
    field_simp
  have hsq : 0 ≤ 𝔼 ω, ((∑ x ∈ Q₁, J ω x) / #Q₁ - (∑ x ∈ Q₂, J ω x) / #Q₂) ^ 2 :=
    expect_nonneg fun ω _ ↦ sq_nonneg _
  simp_rw [sub_sq, mul_assoc] at hsq
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, hcross] at hsq
  have hpq : p ≠ q := by
    rintro rfl
    simpa [(hQ₁ p hp).2] using Sum.not_isLeft.2 (hQ₂ p hq).2
  rw [blockMean_mul_swap v₁ v₂ hpq (hQ₁ p hp).1 (hQ₂ q hq).1]
  change _ ≤ _ - c
  linarith

end Blocks

/-! ### Counting pairs and unpaired half-edges -/

section Counting

/-- How a count of the pairs of `f` that are related by `R` changes when a pair `{x, y}` is
added. -/
private lemma card_rel_mul_swap {H : Type*} [Fintype H] [DecidableEq H] (R : H → H → Prop)
    [DecidableRel R] {f : Perm H} {x y : H} (hxy : x ≠ y) (hx : f x = x) (hy : f y = y) :
    #{h | R h ((f * swap x y) h)} + (if R x x then 1 else 0) + (if R y y then 1 else 0) =
      #{h | R h (f h)} + (if R x y then 1 else 0) + if R y x then 1 else 0 := by
  have hrest : ∑ h ∈ (univ.erase x).erase y, (if R h ((f * swap x y) h) then 1 else 0) =
      ∑ h ∈ (univ.erase x).erase y, if R h (f h) then 1 else 0 := by
    refine sum_congr rfl fun h hh ↦ ?_
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (ne_of_mem_erase (mem_of_mem_erase hh))
      (ne_of_mem_erase hh)]
  have hy' : y ∈ univ.erase x := mem_erase.2 ⟨hxy.symm, mem_univ y⟩
  simp_rw [card_filter]
  rw [← add_sum_erase univ _ (mem_univ x), ← add_sum_erase _ _ hy', hrest,
    ← add_sum_erase univ (fun h ↦ if R h (f h) then 1 else 0) (mem_univ x),
    ← add_sum_erase _ (fun h ↦ if R h (f h) then 1 else 0) hy']
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, hx, hy]
  omega

variable {H₁ H₂ : Type*} [Fintype H₁] [Fintype H₂]

/-- The number of pairs of `f` that join the two blocks. -/
private def crossCount (f : Perm (H₁ ⊕ H₂)) : ℕ := #{h | h.isLeft ∧ (f h).isRight}

variable [DecidableEq H₁] [DecidableEq H₂]

/-- The number of unpaired half-edges in the first block. -/
private def freeLeft (f : Perm (H₁ ⊕ H₂)) : ℕ := #{h | f h = h ∧ h.isLeft}

/-- The number of unpaired half-edges in the second block. -/
private def freeRight (f : Perm (H₁ ⊕ H₂)) : ℕ := #{h | f h = h ∧ h.isRight}

private lemma count_mul_swap {f : Perm (H₁ ⊕ H₂)} {x y : H₁ ⊕ H₂} (hxy : x ≠ y) (hx : f x = x)
    (hy : f y = y) :
    crossCount (f * swap x y) =
        crossCount f + (if x.isLeft ∧ y.isRight then 1 else 0) +
          (if y.isLeft ∧ x.isRight then 1 else 0) ∧
      freeLeft (f * swap x y) + (if x.isLeft then 1 else 0) + (if y.isLeft then 1 else 0) =
        freeLeft f ∧
      freeRight (f * swap x y) + (if x.isRight then 1 else 0) + (if y.isRight then 1 else 0) =
        freeRight f := by
  have h1 := card_rel_mul_swap (fun a b : H₁ ⊕ H₂ ↦ a.isLeft ∧ b.isRight) hxy hx hy
  have h2 := card_rel_mul_swap (fun a b : H₁ ⊕ H₂ ↦ b = a ∧ a.isLeft) hxy hx hy
  have h3 := card_rel_mul_swap (fun a b : H₁ ⊕ H₂ ↦ b = a ∧ a.isRight) hxy hx hy
  have hno : ∀ a : H₁ ⊕ H₂, (if a.isLeft ∧ a.isRight then 1 else 0) = 0 := by
    rintro (a | a) <;> simp
  simp only [hno, add_zero] at h1
  simp only [hxy, hxy.symm, false_and, true_and, ite_false, add_zero] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- If a pair of `f` joins the two blocks, then `f` arises from a partial pairing `g` by adding such
a pair `{p, q}`. -/
private lemma exists_remove {f : Perm (H₁ ⊕ H₂)} (hf : ∀ h, f (f h) = h) (hc : crossCount f ≠ 0) :
    ∃ (g : Perm (H₁ ⊕ H₂)) (p q : H₁ ⊕ H₂), (∀ h, g (g h) = h) ∧ g p = p ∧ g q = q ∧ p.isLeft ∧
      q.isRight ∧ p ≠ q ∧ g * swap p q = f := by
  obtain ⟨p, hp⟩ := card_ne_zero.1 hc
  obtain ⟨hpl, hpr⟩ := (mem_filter.1 hp).2
  have hne : p ≠ f p := fun h ↦ Sum.not_isLeft.2 (h ▸ hpr) hpl
  exact ⟨f * swap p (f p), p, f p, invol_mul_swap hf (Or.inr rfl), by simp [hf], by simp, hpl, hpr,
    hne, by simp [mul_assoc]⟩

end Counting

/-! ### Comparing one block with two -/

section Interpolation

variable {V₁ V₂ H₁ H₂ : Type*} [Fintype V₁] [Fintype V₂]
  [Fintype H₁] [Fintype H₂] [DecidableEq H₁] [DecidableEq H₂]

/-- If `A` bounds the mean from below for every partial pairing without pairs joining the two
blocks, then `A - b / w - A / w ^ 2 * ((l - 2 * w) ^ 2 + b)` does so for every partial pairing with
`b` pairs joining the two blocks and `4 * w` unpaired half-edges, `l` of them in the first
block. -/
private lemma blockMean_ge_of_free (v₁ : H₁ → V₁) (v₂ : H₂ → V₂) {A : ℝ} (hA : 0 ≤ A) {w : ℕ}
    (hw : 0 < w) (hbase : ∀ f : Perm (H₁ ⊕ H₂), (∀ h, f (f h) = h) → crossCount f = 0 →
      A ≤ blockMean v₁ v₂ f) (b : ℕ) :
    ∀ f : Perm (H₁ ⊕ H₂), (∀ h, f (f h) = h) → crossCount f = b →
      freeLeft f + freeRight f = 4 * w →
      A - b / w - A / w ^ 2 * ((freeLeft f - 2 * w) ^ 2 + b) ≤ blockMean v₁ v₂ f := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  induction b with
  | zero =>
    intro f hf hb _
    refine le_trans ?_ (hbase f hf hb)
    have : 0 ≤ A / (w : ℝ) ^ 2 * ((freeLeft f - 2 * w) ^ 2 + ((0 : ℕ) : ℝ)) := by positivity
    simp only [Nat.cast_zero, zero_div] at this ⊢
    linarith
  | succ b ih =>
    intro f hf hb hfree
    have hR : (freeRight f : ℝ) = 4 * w - freeLeft f := by
      have : (freeLeft f : ℝ) + freeRight f = 4 * w := by exact_mod_cast hfree
      linarith
    by_cases hbig : (w : ℝ) ^ 2 ≤ (freeLeft f - 2 * w) ^ 2
    · refine le_trans ?_ (blockMean_nonneg v₁ v₂ f)
      have h1 : A ≤ A / (w : ℝ) ^ 2 * ((freeLeft f - 2 * w) ^ 2 + ((b + 1 : ℕ) : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (hbig.trans (le_add_of_nonneg_right (by positivity))) hA
      have h2 : 0 ≤ ((b + 1 : ℕ) : ℝ) / w := by positivity
      linarith
    · obtain ⟨hlt1, hlt2⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq (not_le.1 hbig) hw'.le)
      obtain ⟨g, p, q, hg, hp, hq, hpl, hqr, hpq, rfl⟩ := exists_remove hf (by omega)
      obtain ⟨hc, hL₀, hR₀⟩ := count_mul_swap hpq hp hq
      simp only [hpl, hqr, Sum.not_isRight.2 hpl, Sum.not_isLeft.2 hqr, and_self,
        Bool.false_eq_true, ite_true, ite_false, add_zero] at hc hL₀ hR₀
      generalize hfL : freeLeft (g * swap p q) = L at *
      generalize hfR : freeRight (g * swap p q) = R at *
      have hcg : crossCount g = b := by omega
      have hwL : (w : ℝ) ≤ freeLeft g := by rw [← hL₀]; push_cast; linarith
      have hwR : (w : ℝ) ≤ freeRight g := by rw [← hR₀]; push_cast; linarith
      have hL1 : 1 ≤ L := by
        have : (0 : ℝ) < L := by linarith
        exact_mod_cast this
      have hR1 : 1 ≤ R := by
        have : (0 : ℝ) < R := by linarith
        exact_mod_cast this
      have hG₁ : ∀ x y, x ≠ y → g x = x ∧ x.isLeft → g y = y ∧ y.isLeft →
          A - b / w - A / w ^ 2 * (((L - 1 : ℝ) - 2 * w) ^ 2 + b) ≤
            blockMean v₁ v₂ (g * swap x y) := by
        rintro x y hxy ⟨hx, hxl⟩ ⟨hy, hyl⟩
        obtain ⟨h1, h2, h3⟩ := count_mul_swap hxy hx hy
        simp only [hxl, hyl, Sum.not_isRight.2 hxl, Sum.not_isRight.2 hyl, and_false,
          Bool.false_eq_true, ite_true, ite_false, add_zero] at h1 h2 h3
        have := ih _ (invol_mul_swap hg (Or.inl ⟨hx, hy⟩)) (h1.trans hcg) (by omega)
        have h4 : (freeLeft (g * swap x y) : ℝ) = L - 1 := by
          rw [eq_sub_iff_add_eq]
          exact_mod_cast (by omega : freeLeft (g * swap x y) + 1 = L)
        rwa [h4] at this
      have hG₂ : ∀ x y, x ≠ y → g x = x ∧ x.isRight → g y = y ∧ y.isRight →
          A - b / w - A / w ^ 2 * (((L + 1 : ℝ) - 2 * w) ^ 2 + b) ≤
            blockMean v₁ v₂ (g * swap x y) := by
        rintro x y hxy ⟨hx, hxr⟩ ⟨hy, hyr⟩
        obtain ⟨h1, h2, h3⟩ := count_mul_swap hxy hx hy
        simp only [hxr, hyr, Sum.not_isLeft.2 hxr, Sum.not_isLeft.2 hyr, false_and,
          Bool.false_eq_true, ite_true, ite_false, add_zero] at h1 h2 h3
        have := ih _ (invol_mul_swap hg (Or.inl ⟨hx, hy⟩)) (h1.trans hcg) (by omega)
        have h4 : (freeLeft (g * swap x y) : ℝ) = L + 1 := by
          rw [h2, ← hL₀]; push_cast; ring
        rwa [h4] at this
      have key := blockMean_cross_ge v₁ v₂ hg (Q₁ := {h | g h = h ∧ h.isLeft})
        (Q₂ := {h | g h = h ∧ h.isRight}) (by simp) (by simp)
        (by change 2 ≤ freeLeft g; omega) (by change 2 ≤ freeRight g; omega)
        (fun x hx y hy hxy ↦ hG₁ x y hxy (mem_filter.1 hx).2 (mem_filter.1 hy).2)
        (fun x hx y hy hxy ↦ hG₂ x y hxy (mem_filter.1 hx).2 (mem_filter.1 hy).2)
        (mem_filter.2 ⟨mem_univ p, hp, hpl⟩) (mem_filter.2 ⟨mem_univ q, hq, hqr⟩)
      change _ - (1 / (freeLeft g : ℝ) + 1 / (freeRight g : ℝ)) / 2 ≤ _ at key
      have e1 : 1 / (freeLeft g : ℝ) ≤ 1 / w := one_div_le_one_div_of_le hw' hwL
      have e2 : 1 / (freeRight g : ℝ) ≤ 1 / w := one_div_le_one_div_of_le hw' hwR
      refine le_trans ?_ key
      push_cast
      rw [add_div (b : ℝ) 1 (w : ℝ)]
      linear_combination e1 / 2 + e2 / 2

/-- If `A` bounds the mean from below for every partial pairing without pairs joining the two
blocks, then `A - b / w - A / w ^ 2 * b - k` does so for every partial pairing with `b` pairs
joining the two blocks and `2 * w - k` unpaired half-edges in each block. -/
private lemma blockMean_ge_of_free_add (v₁ : H₁ → V₁) (v₂ : H₂ → V₂) {A : ℝ} (hA : 0 ≤ A) {w : ℕ}
    (hw : 0 < w) (hbase : ∀ f : Perm (H₁ ⊕ H₂), (∀ h, f (f h) = h) → crossCount f = 0 →
      A ≤ blockMean v₁ v₂ f) (k : ℕ) :
    ∀ f : Perm (H₁ ⊕ H₂), (∀ h, f (f h) = h) → freeLeft f + k = 2 * w →
      freeRight f + k = 2 * w →
      A - crossCount f / w - A / w ^ 2 * crossCount f - k ≤ blockMean v₁ v₂ f := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  induction k with
  | zero =>
    intro f hf hL hR
    have := blockMean_ge_of_free v₁ v₂ hA hw hbase _ f hf rfl (by omega)
    have h1 : (freeLeft f : ℝ) = 2 * w := by exact_mod_cast hL
    rw [h1] at this
    simpa using this
  | succ k ih =>
    intro f hf hL hR
    by_cases hc : crossCount f = 0
    · refine le_trans ?_ (hbase f hf hc)
      rw [hc]
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      simp only [Nat.cast_zero, zero_div, mul_zero]
      linarith
    · obtain ⟨g, p, q, hg, hp, hq, hpl, hqr, hpq, rfl⟩ := exists_remove hf hc
      obtain ⟨hc', hL₀, hR₀⟩ := count_mul_swap hpq hp hq
      simp only [hpl, hqr, Sum.not_isRight.2 hpl, Sum.not_isLeft.2 hqr, and_self,
        Bool.false_eq_true, ite_true, ite_false, add_zero] at hc' hL₀ hR₀
      have h1 := ih g hg (by omega) (by omega)
      have h2 : blockMean v₁ v₂ g - 1 ≤ blockMean v₁ v₂ (g * swap p q) := by
        rw [blockMean_mul_swap v₁ v₂ hpq hp hq]
        have h3 : 𝔼 ω : Perm H₁ × Perm H₂, core (blockMap v₁ v₂ ω) g p *
            core (blockMap v₁ v₂ ω) g q ≤ 1 :=
          expect_le univ_nonempty fun ω _ ↦
            (mul_le_of_le_one_right (core_nonneg _ _ _) (core_le_one _ _ _)).trans
              (core_le_one _ _ _)
        linarith
      generalize crossCount (g * swap p q) = c at *
      have h3 : (crossCount g : ℝ) ≤ c := by exact_mod_cast (by omega : crossCount g ≤ c)
      have h4 : (crossCount g : ℝ) / w ≤ c / w := by gcongr
      have h5 : A / (w : ℝ) ^ 2 * crossCount g ≤ A / (w : ℝ) ^ 2 * c := by gcongr
      push_cast
      linarith

end Interpolation

/-! ### Means over complete pairings -/

section Means

/-- `f` pairs all the half-edges: it is an involution without fixed points. -/
private def IsPairing {H : Type*} (f : Perm H) : Prop := (∀ h, f (f h) = h) ∧ ∀ h, f h ≠ h

variable {V H : Type*}

private lemma IsPairing.conj {f : Perm H} (hf : IsPairing f) (ρ : Perm H) :
    IsPairing (ρ * f * ρ⁻¹) := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := ρ.surjective h
    simp [hf.1]
  · intro h
    obtain ⟨k, rfl⟩ := ρ.surjective h
    simpa using hf.2 k

private lemma isPairing_conj_iff {f : Perm H} (ρ : Perm H) :
    IsPairing (ρ * f * ρ⁻¹) ↔ IsPairing f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj ρ⟩
  simpa [mul_assoc] using h.conj ρ⁻¹

variable [Fintype H]

private lemma exists_isPairing (h : Even (Fintype.card H)) : ∃ f : Perm H, IsPairing f := by
  obtain ⟨m, hm⟩ := h
  have e : H ≃ Fin m × Bool := Fintype.equivOfCardEq (by simp [hm]; ring)
  refine ⟨e.symm.permCongr ((Equiv.refl _).prodCongr Equiv.boolNot), fun h ↦ ?_, fun h hh ↦ ?_⟩
  · simp only [permCongr_apply, symm_symm, apply_symm_apply, symm_apply_eq]
    ext <;> simp
  · have := congrArg (fun x ↦ (e x).2) hh
    simp [permCongr_apply] at this

variable [DecidableEq H]

private lemma card_fixed_mod_two {f : Perm H} (hf : ∀ h, f (f h) = h) :
    #{h | f h = h} ≡ Fintype.card H [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := Perm.card_compl_support_modEq (σ := f) (p := 2) (n := 1)
    (by rw [pow_one, sq]; exact Equiv.ext hf)
  have h2 : f.supportᶜ = ({h | f h = h} : Finset H) := by ext; simp
  rwa [h2] at h1

omit [DecidableEq H] in
private lemma IsPairing.even_card {f : Perm H} (hf : IsPairing f) : Even (Fintype.card H) := by
  classical
  have h1 := card_fixed_mod_two hf.1
  have h2 : #{h | f h = h} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]; exact fun h _ ↦ hf.2 h
  rw [h2] at h1
  exact Nat.even_iff.2 h1.symm

private lemma IsPairing.cycleType {f : Perm H} (hf : IsPairing f) :
    f.cycleType = Multiset.replicate (Fintype.card H / 2) 2 := by
  rcases isEmpty_or_nonempty H with hH | ⟨⟨h⟩⟩
  · simp [Subsingleton.elim f 1]
  have h1 : orderOf f = 2 :=
    orderOf_eq_prime (by rw [sq]; exact Equiv.ext hf.1) fun h1 ↦ hf.2 h (by simp [h1])
  obtain ⟨n, hn⟩ := Perm.cycleType_prime_order (by rw [h1]; exact Nat.prime_two)
  rw [h1] at hn
  have h2 := f.sum_cycleType
  have h3 : f.support = univ := by ext x; simp [hf.2 x]
  rw [hn, h3, card_univ, Multiset.sum_replicate, smul_eq_mul] at h2
  rw [hn, ← h2, Nat.mul_div_cancel _ two_pos]

open scoped Classical in
/-- The finite set of the complete pairings of `H`. -/
private noncomputable def pairings (H : Type*) [Fintype H] [DecidableEq H] : Finset (Perm H) :=
  univ.filter IsPairing

private lemma mem_pairings {f : Perm H} : f ∈ pairings H ↔ IsPairing f := by simp [pairings]

/-- Averaging over the conjugates of one complete pairing is averaging over all complete
pairings. -/
private lemma expect_conj (F : Perm H → ℝ) {g : Perm H} (hg : IsPairing g) :
    𝔼 π : Perm H, F (π * g * π⁻¹) = 𝔼 f ∈ pairings H, F f := by
  have h1 : ∀ f ∈ pairings H, 𝔼 π : Perm H, F (π * f * π⁻¹) = 𝔼 π : Perm H, F (π * g * π⁻¹) := by
    intro f hf
    obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm H, ρ * g * ρ⁻¹ = f := isConj_iff.1
      (Perm.isConj_iff_cycleType_eq.2 (hg.cycleType.trans (mem_pairings.1 hf).cycleType.symm))
    exact Fintype.expect_equiv (Equiv.mulRight ρ) _ _ fun π ↦ by simp [mul_assoc]
  rw [← expect_const (s := pairings H) ⟨g, mem_pairings.2 hg⟩ (𝔼 π : Perm H, F (π * g * π⁻¹)),
    ← expect_congr rfl h1, expect_comm]
  rw [← Fintype.expect_const (ι := Perm H) (𝔼 f ∈ pairings H, F f)]
  refine expect_congr rfl fun π _ ↦ ?_
  exact expect_equiv (MulAut.conj π).toEquiv
    (fun f ↦ by simp [mem_pairings, isPairing_conj_iff]) fun f _ ↦ by simp

variable [Fintype V]

/-- The mean of `indepMax` for the partial pairing `f` when the half-edges are permuted uniformly
at random. -/
private noncomputable def relabelMean (v : H → V) (f : Perm H) : ℝ :=
  𝔼 π : Perm H, (indepMax (v ∘ π) f : ℝ)

/-- The mean of `indepMax` over all complete pairings. -/
private noncomputable def pairingMean (v : H → V) : ℝ := 𝔼 f ∈ pairings H, (indepMax v f : ℝ)

private lemma relabelMean_eq_pairingMean (v : H → V) {g : Perm H} (hg : IsPairing g) :
    relabelMean v g = pairingMean v := by
  unfold relabelMean pairingMean
  rw [← expect_conj (fun f ↦ (indepMax v f : ℝ)) hg]
  exact expect_congr rfl fun π _ ↦ by rw [indepMax_conj]

private lemma pairingMean_nonneg (v : H → V) : 0 ≤ pairingMean v :=
  expect_nonneg fun _ _ ↦ Nat.cast_nonneg _

private lemma pairingMean_le (v : H → V) : pairingMean v ≤ Fintype.card V := by
  rcases (pairings H).eq_empty_or_nonempty with h | h
  · simp [pairingMean, h]
  · exact expect_le h fun _ _ ↦ by exact_mod_cast indepMax_le _ _

private lemma pairingMean_equiv {V' H' : Type*} [Fintype V'] [Fintype H'] [DecidableEq H']
    (eV : V ≃ V') (eH : H ≃ H') {v : H → V} {v' : H' → V'} (hv : ∀ h, v' (eH h) = eV (v h)) :
    pairingMean v = pairingMean v' := by
  refine expect_equiv eH.permCongr (fun f ↦ ?_) fun f _ ↦ by rw [indepMax_equiv eV eH hv]
  simp only [mem_pairings, IsPairing]
  refine and_congr ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩ ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · simp [h]
  · simpa using h (eH k)
  · intro hk
    exact h (eH.symm k) (by simpa [permCongr_apply, ← eq_symm_apply] using hk)
  · intro hk
    exact h (eH k) (by simp [hk])

/-- When the number of half-edges is even, the mean for a partial pairing with at most `n` unpaired
half-edges is at least the mean over the complete pairings. -/
private lemma pairingMean_le_relabelMean (hH : Even (Fintype.card H)) (v : H → V) (n : ℕ) :
    ∀ f : Perm H, (∀ h, f (f h) = h) → #{h | f h = h} ≤ n →
      pairingMean v ≤ relabelMean v f := by
  have hz : ∀ f : Perm H, (∀ h, f (f h) = h) → #{h | f h = h} = 0 →
      pairingMean v ≤ relabelMean v f := fun f hf h0 ↦
    (relabelMean_eq_pairingMean v ⟨hf, fun h hh ↦ by
      simpa [hh] using (filter_eq_empty_iff.1 (card_eq_zero.1 h0)) (mem_univ h)⟩).ge
  induction n with
  | zero => exact fun f hf h0 ↦ hz f hf (by omega)
  | succ n ih =>
    intro f hf hn
    by_cases h0 : #{h | f h = h} = 0
    · exact hz f hf h0
    have h2 : 1 < #{h | f h = h} := by
      have h3 := card_fixed_mod_two hf
      rw [Nat.ModEq, Nat.even_iff.1 hH] at h3
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h2
    simp only [mem_filter, mem_univ, true_and] at hx hy
    have hlt := card_rel_mul_swap (fun a b ↦ b = a) hxy hx hy
    simp only [hxy, hxy.symm, ite_true, ite_false, add_zero] at hlt
    refine (ih _ (invol_mul_swap hf (Or.inl ⟨hx, hy⟩)) (by omega)).trans
      (expect_le_expect fun π _ ↦ ?_)
    rw [indepMax_mul_swap hxy hx hy]
    have := mul_nonneg (core_nonneg (v ∘ π) f x) (core_nonneg (v ∘ π) f y)
    linarith

end Means

section TwoBlocks

variable {V₁ V₂ H₁ H₂ : Type*} [Fintype V₁] [Fintype V₂]

private lemma add_indepMax_le_sumCongr (u₁ : H₁ → V₁) (u₂ : H₂ → V₂) (f₁ : Perm H₁)
    (f₂ : Perm H₂) :
    indepMax u₁ f₁ + indepMax u₂ f₂ ≤ indepMax (Sum.map u₁ u₂) (sumCongr f₁ f₂) := by
  obtain ⟨S₁, h₁, hc₁⟩ := exists_indep u₁ f₁
  obtain ⟨S₂, h₂, hc₂⟩ := exists_indep u₂ f₂
  rw [← hc₁, ← hc₂, ← card_disjSum]
  refine Indep.card_le ?_
  rintro (h | h) hh
  · simpa using h₁ h (by simpa using hh)
  · simpa using h₂ h (by simpa using hh)

variable [Fintype H₁] [Fintype H₂] [DecidableEq H₁] [DecidableEq H₂]

private lemma blockMean_ge_of_crossCount_eq_zero (h₁ : Even (Fintype.card H₁))
    (h₂ : Even (Fintype.card H₂)) (v₁ : H₁ → V₁) (v₂ : H₂ → V₂) {f : Perm (H₁ ⊕ H₂)}
    (hf : ∀ h, f (f h) = h) (hc : crossCount f = 0) :
    pairingMean v₁ + pairingMean v₂ ≤ blockMean v₁ v₂ f := by
  have hmaps : Set.MapsTo f (Set.range (inl : H₁ → H₁ ⊕ H₂)) (Set.range inl) := by
    rintro _ ⟨h, rfl⟩
    have := (filter_eq_empty_iff.1 (card_eq_zero.1 hc)) (mem_univ (inl h))
    obtain ⟨k, hk⟩ := Sum.isLeft_iff.1 (by simpa using this : (f (inl h)).isLeft)
    exact ⟨k, hk.symm⟩
  obtain ⟨⟨f₁, f₂⟩, rfl⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
  rw [Perm.sumCongrHom_apply] at hf ⊢
  have hf₁ : ∀ h, f₁ (f₁ h) = h := fun h ↦ by simpa using hf (inl h)
  have hf₂ : ∀ h, f₂ (f₂ h) = h := fun h ↦ by simpa using hf (inr h)
  calc pairingMean v₁ + pairingMean v₂ ≤ relabelMean v₁ f₁ + relabelMean v₂ f₂ :=
        add_le_add (pairingMean_le_relabelMean h₁ v₁ _ f₁ hf₁ le_rfl)
          (pairingMean_le_relabelMean h₂ v₂ _ f₂ hf₂ le_rfl)
    _ = 𝔼 ω : Perm H₁ × Perm H₂,
          ((indepMax (v₁ ∘ ω.1) f₁ : ℝ) + (indepMax (v₂ ∘ ω.2) f₂ : ℝ)) := by
        rw [expect_add_distrib, ← univ_product_univ, expect_product, expect_product]
        simp only [Fintype.expect_const]
        rfl
    _ ≤ blockMean v₁ v₂ (sumCongr f₁ f₂) := expect_le_expect fun ω _ ↦ by
        exact_mod_cast add_indepMax_le_sumCongr (v₁ ∘ ω.1) (v₂ ∘ ω.2) f₁ f₂

/-- The mean of `indepMax` on the disjoint union of two blocks is an average of the means
`blockMean`. -/
private lemma relabelMean_sumMap (v₁ : H₁ → V₁) (v₂ : H₂ → V₂) (f : Perm (H₁ ⊕ H₂)) :
    relabelMean (Sum.map v₁ v₂) f = 𝔼 σ : Perm (H₁ ⊕ H₂), blockMean v₁ v₂ (σ * f * σ⁻¹) := by
  have h1 : ∀ ω : Perm H₁ × Perm H₂, relabelMean (Sum.map v₁ v₂) f =
      𝔼 σ : Perm (H₁ ⊕ H₂), (indepMax (blockMap v₁ v₂ ω) (σ * f * σ⁻¹) : ℝ) := fun ω ↦ by
    refine (Fintype.expect_equiv (Equiv.mulLeft (sumCongr ω.1 ω.2)) _ _ fun σ ↦ ?_).symm
    rw [indepMax_conj]
    congr 2
    funext h
    simp only [Function.comp_apply, coe_mulLeft, Perm.mul_apply, blockMap]
    rcases σ h with k | k <;> simp
  unfold blockMean
  rw [expect_comm, ← expect_congr rfl fun ω _ ↦ h1 ω, Fintype.expect_const]

/-- For two blocks with an even number of half-edges each, the mean of `indepMax` over the complete
pairings of their disjoint union is at least the sum of the means of the two blocks, up to an
explicit error. -/
private lemma pairingMean_sumMap_ge (h₁ : Even (Fintype.card H₁)) (h₂ : Even (Fintype.card H₂))
    (v₁ : H₁ → V₁) (v₂ : H₂ → V₂) {w : ℕ} (hw : 0 < w) :
    pairingMean v₁ + pairingMean v₂ - Fintype.card H₁ / w
      - (Fintype.card V₁ + Fintype.card V₂) / w ^ 2 * Fintype.card H₁ - 2 * w ≤
      pairingMean (Sum.map v₁ v₂) := by
  obtain ⟨f, hf⟩ := exists_isPairing (H := H₁ ⊕ H₂) (by rw [Fintype.card_sum]; exact h₁.add h₂)
  rw [← relabelMean_eq_pairingMean _ hf, relabelMean_sumMap]
  refine le_expect univ_nonempty fun σ _ ↦ ?_
  have hσ := hf.conj σ
  have hL : freeLeft (σ * f * σ⁻¹) = 0 := by
    unfold freeLeft; rw [card_eq_zero, filter_eq_empty_iff]; exact fun h _ hh ↦ hσ.2 h hh.1
  have hR : freeRight (σ * f * σ⁻¹) = 0 := by
    unfold freeRight; rw [card_eq_zero, filter_eq_empty_iff]; exact fun h _ hh ↦ hσ.2 h hh.1
  have hA : 0 ≤ pairingMean v₁ + pairingMean v₂ :=
    add_nonneg (pairingMean_nonneg _) (pairingMean_nonneg _)
  have hA' : pairingMean v₁ + pairingMean v₂ ≤ Fintype.card V₁ + Fintype.card V₂ :=
    add_le_add (pairingMean_le _) (pairingMean_le _)
  have key := blockMean_ge_of_free_add v₁ v₂ hA hw
    (fun k hk hc ↦ blockMean_ge_of_crossCount_eq_zero h₁ h₂ v₁ v₂ hk hc) (2 * w) _ hσ.1
    (by omega) (by omega)
  have hc : (crossCount (σ * f * σ⁻¹) : ℝ) ≤ Fintype.card H₁ := by
    have : crossCount (σ * f * σ⁻¹) ≤ #{h : H₁ ⊕ H₂ | h.isLeft} :=
      card_le_card fun h hh ↦ mem_filter.2 ⟨mem_univ h, (mem_filter.1 hh).2.1⟩
    rw [card_filter, Fintype.sum_sum_type] at this
    exact_mod_cast (by simpa using this : crossCount (σ * f * σ⁻¹) ≤ Fintype.card H₁)
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have e1 : (crossCount (σ * f * σ⁻¹) : ℝ) / w ≤ Fintype.card H₁ / w := by gcongr
  have e2 : (pairingMean v₁ + pairingMean v₂) / (w : ℝ) ^ 2 * crossCount (σ * f * σ⁻¹) ≤
      (Fintype.card V₁ + Fintype.card V₂) / (w : ℝ) ^ 2 * Fintype.card H₁ := by gcongr
  push_cast at key
  linarith

end TwoBlocks

/-! ### Sequences that are superadditive up to an error -/

section Superadditive

private lemma rpow_split {q : ℕ} (hq : 2 ≤ q) :
    (13 / 12 : ℝ) * (q : ℝ) ^ (2 / 3 : ℝ) ≤
      ((q / 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) + ((q - q / 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
  have key : ∀ {x b : ℝ}, 0 < x → x ≤ b → x * b ^ (-(1 / 3) : ℝ) ≤ x ^ (2 / 3 : ℝ) := by
    intro x b hx hxb
    have h1 : x ^ (2 / 3 : ℝ) = x * x ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_one_add' hx.le (by norm_num)]; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxb (by norm_num)) hx.le
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hx : (0 : ℝ) < (q / 2 : ℕ) := by exact_mod_cast (by omega : 0 < q / 2)
  have hy : (0 : ℝ) < (q - q / 2 : ℕ) := by exact_mod_cast (by omega : 0 < q - q / 2)
  have hsum : ((q / 2 : ℕ) : ℝ) + ((q - q / 2 : ℕ) : ℝ) = q := by
    exact_mod_cast (by omega : q / 2 + (q - q / 2) = q)
  have h3 : (q : ℝ) ≤ 3 * (q / 2 : ℕ) := by exact_mod_cast (by omega : q ≤ 3 * (q / 2))
  have h2 : ((q / 2 : ℕ) : ℝ) ≤ q / 2 := by
    rw [le_div_iff₀ two_pos]; exact_mod_cast (by omega : q / 2 * 2 ≤ q)
  have e1 := key hx h2
  have e2 := key hy (by linarith : ((q - q / 2 : ℕ) : ℝ) ≤ q)
  have hhalf : ((q : ℝ) / 2) ^ (-(1 / 3) : ℝ) = (q : ℝ) ^ (-(1 / 3) : ℝ) * 2 ^ (1 / 3 : ℝ) := by
    rw [Real.div_rpow hq0.le two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul]
  have h54 : (5 / 4 : ℝ) ≤ 2 ^ (1 / 3 : ℝ) := by
    have h : ((5 / 4 : ℝ) ^ 3) ^ (((3 : ℕ) : ℝ)⁻¹) = 5 / 4 :=
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [← h, one_div]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have hpow : (q : ℝ) ^ (2 / 3 : ℝ) = q * (q : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_one_add' hq0.le (by norm_num)]; norm_num
  have ht : (0 : ℝ) < (q : ℝ) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hq0 _
  rw [hhalf] at e1
  rw [hpow]
  generalize (q : ℝ) ^ (-(1 / 3) : ℝ) = t at *
  generalize ((q / 2 : ℕ) : ℝ) = x at *
  generalize ((q - q / 2 : ℕ) : ℝ) = y at *
  have e3 : x * (t * (5 / 4)) ≤ x * (t * 2 ^ (1 / 3 : ℝ)) := by gcongr
  nlinarith [mul_pos hx ht, mul_pos hy ht, mul_le_mul_of_nonneg_right h3 ht.le]

variable {a : ℕ → ℝ} {C : ℝ}

private lemma mul_le_of_nearSuperadditive (hC : 0 ≤ C)
    (hs : ∀ m n, a m + a n - C * ((m + n : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ a (m + n)) (m : ℕ) (q : ℕ)
    (hq : 1 ≤ q) :
    q * (a m - 12 * C * (m : ℝ) ^ (2 / 3 : ℝ)) +
      12 * C * (m : ℝ) ^ (2 / 3 : ℝ) * (q : ℝ) ^ (2 / 3 : ℝ) ≤ a (q * m) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.lt_or_ge q 2 with h | h
    · obtain rfl : q = 1 := by omega
      simp
    · have h1 := ih (q / 2) (by omega) (by omega)
      have h2 := ih (q - q / 2) (by omega) (by omega)
      have h3 := hs (q / 2 * m) ((q - q / 2) * m)
      rw [← add_mul, show q / 2 + (q - q / 2) = q by omega] at h3
      push_cast [Real.mul_rpow] at h3
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h3
      have h4 := rpow_split h
      have h5 : ((q / 2 : ℕ) : ℝ) + ((q - q / 2 : ℕ) : ℝ) = q := by
        exact_mod_cast (by omega : q / 2 + (q - q / 2) = q)
      have h6 : 0 ≤ C * (m : ℝ) ^ (2 / 3 : ℝ) := by positivity
      have h7 := mul_le_mul_of_nonneg_left h4 h6
      rw [← h5]
      generalize (m : ℝ) ^ (2 / 3 : ℝ) = t at *
      rw [h5]
      generalize ((q / 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) = x at *
      generalize ((q - q / 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) = y at *
      generalize (q : ℝ) ^ (2 / 3 : ℝ) = z at *
      rw [← h5]
      linarith

/-- A nonnegative sequence `a` of at most linear growth that is superadditive up to an error of
order `n ^ (2 / 3)` has a limit of `a n / n`. -/
private lemma exists_tendsto_div (hC : 0 ≤ C) {M : ℝ} (h0 : ∀ n, 0 ≤ a n)
    (hM : ∀ n, a n ≤ M * n)
    (hs : ∀ m n, a m + a n - C * ((m + n : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ a (m + n)) :
    ∃ c, Tendsto (fun n : ℕ ↦ a n / n) atTop (𝓝 c) := by
  have hdecay : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hpow : ∀ n : ℕ, 0 < n → (n : ℝ) ^ (2 / 3 : ℝ) / n = (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_eq_iff hn'.ne', ← Real.rpow_add_one hn'.ne']; norm_num
  have hlow : ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      a m / m - 12 * C * (m : ℝ) ^ (-(1 / 3) : ℝ) - ε ≤ a n / n := by
    intro m hm ε hε
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    set X : ℝ := a m - 12 * C * (m : ℝ) ^ (2 / 3 : ℝ) with hX
    have h1 : Tendsto (fun n : ℕ ↦ |X| / n + C * (n : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat |X|).add (hdecay.const_mul C)
    filter_upwards [h1.eventually (gt_mem_nhds hε), eventually_ge_atTop m] with n hn hmn
    have hn0 : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hq : 1 ≤ n / m := (Nat.one_le_div_iff hm).2 hmn
    have h2 := mul_le_of_nearSuperadditive hC hs m (n / m) hq
    have h3 := hs (n / m * m) (n % m)
    rw [show n / m * m + n % m = n from by rw [mul_comm]; exact Nat.div_add_mod n m] at h3
    have h4 := h0 (n % m)
    have h5 : 0 ≤ 12 * C * (m : ℝ) ^ (2 / 3 : ℝ) * ((n / m : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
      positivity
    have h6 : ((n / m : ℕ) : ℝ) * X - C * (n : ℝ) ^ (2 / 3 : ℝ) ≤ a n := by linarith
    have h7 : a m / m - 12 * C * (m : ℝ) ^ (-(1 / 3) : ℝ) = X / m := by
      rw [hX, sub_div, mul_div_assoc, hpow m hm]
    have h8 : X / m - |X| / n ≤ ((n / m : ℕ) : ℝ) * X / n := by
      have e1 : (n : ℝ) = (n / m : ℕ) * m + (n % m : ℕ) := by
        exact_mod_cast (by rw [mul_comm]; exact (Nat.div_add_mod n m).symm :
          n = n / m * m + n % m)
      have e2 : ((n % m : ℕ) : ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt n hm).le
      have e3 : (0 : ℝ) ≤ (n % m : ℕ) := Nat.cast_nonneg _
      rw [div_sub_div _ _ hm'.ne' hn'.ne', div_le_div_iff₀ (by positivity) hn']
      have e4 : X * n - m * |X| ≤ m * ((n / m : ℕ) * X) := by
        have : X * n = m * ((n / m : ℕ) * X) + (n % m : ℕ) * X := by
          conv_lhs => rw [e1]
          ring
        have e5 : ((n % m : ℕ) : ℝ) * X ≤ m * |X| :=
          (mul_le_mul_of_nonneg_left (le_abs_self X) e3).trans
            (mul_le_mul_of_nonneg_right e2 (abs_nonneg X))
        linarith
      calc (X * n - m * |X|) * n ≤ m * ((n / m : ℕ) * X) * n := by gcongr
        _ = _ := by ring
    have h9 : ((n / m : ℕ) : ℝ) * X / n - C * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ a n / n := by
      rw [← hpow n hn0, ← mul_div_assoc, ← sub_div]
      gcongr
    rw [h7]
    linarith
  have hbdd : ∀ n : ℕ, a n / n ≤ |M| := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    exact (hM n).trans (mul_le_mul_of_nonneg_right (le_abs_self M) hn'.le)
  have hB1 : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ a n / n) :=
    isBoundedUnder_of ⟨|M|, hbdd⟩
  have hB2 : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ a n / n) :=
    isBoundedUnder_of ⟨0, fun n ↦ div_nonneg (h0 n) (Nat.cast_nonneg n)⟩
  refine ⟨liminf (fun n : ℕ ↦ a n / n) atTop, tendsto_of_le_liminf_of_limsup_le le_rfl ?_ hB1 hB2⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine limsup_le_of_le hB2.isCoboundedUnder_le ?_
  have h1 : Tendsto (fun n : ℕ ↦ 12 * C * (n : ℝ) ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
    simpa using hdecay.const_mul (12 * C)
  filter_upwards [h1.eventually (gt_mem_nhds (half_pos hε)), eventually_gt_atTop 0] with m hm hm0
  have := le_liminf_of_le hB1.isCoboundedUnder_ge (hlow m hm0 (ε / 2) (half_pos hε))
  linarith

end Superadditive

/-! ### The mean independence ratio of the pairing model -/

section Model

/-- The half-edges of the pairing model of `d`-regular graphs on `n` vertices: `d` at each
vertex. -/
private abbrev Stub (n d : ℕ) : Type := Σ _ : Fin n, Fin d

private lemma card_stub (n d : ℕ) : Fintype.card (Stub n d) = n * d := by
  simp [Fintype.card_sigma]

/-- The mean of `indepMax` in the pairing model of `d`-regular graphs on `n` vertices. -/
private noncomputable def modelMean (d n : ℕ) : ℝ := pairingMean (Sigma.fst : Stub n d → Fin n)

private lemma modelMean_nonneg (d n : ℕ) : 0 ≤ modelMean d n := pairingMean_nonneg _

private lemma modelMean_le (d n : ℕ) : modelMean d n ≤ n :=
  (pairingMean_le _).trans_eq (by simp)

private lemma modelMean_add_ge {d m n : ℕ} (hm : Even (m * d)) (hn : Even (n * d)) {w : ℕ}
    (hw : 0 < w) :
    modelMean d m + modelMean d n - (m * d : ℕ) / w - (m + n) / w ^ 2 * (m * d : ℕ) - 2 * w ≤
      modelMean d (m + n) := by
  have h1 := pairingMean_sumMap_ge (H₁ := Stub m d) (H₂ := Stub n d) (by rwa [card_stub])
    (by rwa [card_stub]) Sigma.fst Sigma.fst hw
  rw [card_stub, Fintype.card_fin, Fintype.card_fin] at h1
  have h2 : pairingMean (Sum.map (Sigma.fst : Stub m d → Fin m) (Sigma.fst : Stub n d → Fin n)) =
      modelMean d (m + n) :=
    pairingMean_equiv finSumFinEquiv
      ((sumSigmaDistrib fun _ : Fin m ⊕ Fin n ↦ Fin d).symm.trans
        (sigmaCongr finSumFinEquiv fun _ ↦ Equiv.refl _))
      (by rintro (h | h) <;> rfl)
  rwa [h2] at h1

private lemma modelMean_mul_add_ge {d s : ℕ} (hs2 : s ≤ 2) (hs : ∀ k, Even (s * k * d))
    (j k : ℕ) :
    modelMean d (s * j) + modelMean d (s * k) -
      (6 * d + 4) * ((j + k : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ modelMean d (s * (j + k)) := by
  rcases Nat.eq_zero_or_pos (j + k) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := by omega
    have h1 := modelMean_le d (s * 0)
    have h2 := modelMean_nonneg d (s * 0)
    simp only [mul_zero, add_zero, Nat.cast_zero] at h1 h2 ⊢
    rw [Real.zero_rpow (by norm_num)]
    linarith
  set K : ℝ := ((j + k : ℕ) : ℝ) with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact_mod_cast hpos
  set T : ℝ := K ^ (2 / 3 : ℝ) with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow hK1 (by norm_num)
  have hT3 : T ^ 3 = K ^ 2 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]
    norm_num
  have hKT : K ≤ T ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← hT3]
    nlinarith [pow_pos (by linarith : 0 < T) 3]
  have hw : 0 < ⌈T⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hw1 : T ≤ ⌈T⌉₊ := Nat.le_ceil T
  have hw2 : (⌈T⌉₊ : ℝ) ≤ 2 * T := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ T)).le
    linarith
  have key := modelMean_add_ge (hs j) (hs k) hw
  rw [← mul_add] at key
  have hj : ((s * j : ℕ) : ℝ) ≤ 2 * K := by
    rw [hK]; exact_mod_cast (Nat.mul_le_mul hs2 (Nat.le_add_right j k))
  have hjk : ((s * j : ℕ) : ℝ) + ((s * k : ℕ) : ℝ) ≤ 2 * K := by
    rw [hK]; exact_mod_cast (by rw [← mul_add]; exact Nat.mul_le_mul_right _ hs2 :
      s * j + s * k ≤ 2 * (j + k))
  have hT0 : 0 < T := by linarith
  have e1 : ((s * j * d : ℕ) : ℝ) / ⌈T⌉₊ ≤ 2 * d * T := by
    rw [div_le_iff₀ (by linarith)]
    push_cast at hj ⊢
    calc (s : ℝ) * j * d ≤ 2 * K * d := by gcongr
      _ ≤ 2 * T ^ 2 * d := by gcongr
      _ = 2 * d * T * T := by ring
      _ ≤ 2 * d * T * ⌈T⌉₊ := by gcongr
  have e2 : (((s * j : ℕ) : ℝ) + ((s * k : ℕ) : ℝ)) / (⌈T⌉₊ : ℝ) ^ 2 * ((s * j * d : ℕ) : ℝ) ≤
      4 * d * T := by
    calc _ ≤ 2 * K / T ^ 2 * (2 * K * d) := by
          push_cast at hj hjk ⊢
          gcongr
      _ = 4 * d * (K ^ 2 / T ^ 2) := by ring
      _ = 4 * d * T := by rw [← hT3]; field_simp
  push_cast at key e1 e2 ⊢
  linarith

/-- The mean of `indepMax` divided by the number `n` of vertices converges along the `n` for which
the pairing model exists. -/
private lemma exists_modelMean_limit (d : ℕ) : ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, Even (n * d) → |modelMean d n / n - c| ≤ ε := by
  obtain ⟨s, hs0, hs2, hs, hdvd⟩ : ∃ s : ℕ, 0 < s ∧ s ≤ 2 ∧ (∀ k, Even (s * k * d)) ∧
      ∀ n, Even (n * d) → s ∣ n := by
    rcases Nat.even_or_odd d with hd | hd
    · exact ⟨1, one_pos, by norm_num, fun k ↦ hd.mul_left _, fun n _ ↦ one_dvd n⟩
    · refine ⟨2, two_pos, le_rfl, fun k ↦ (even_two_mul k).mul_right d, fun n hn ↦ ?_⟩
      exact ((Nat.even_mul.1 hn).resolve_right (Nat.not_even_iff_odd.2 hd)).two_dvd
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
  obtain ⟨c, hc⟩ := exists_tendsto_div (a := fun k ↦ modelMean d (s * k)) (C := 6 * d + 4)
    (by positivity) (M := 2) (fun k ↦ modelMean_nonneg _ _)
    (fun k ↦ (modelMean_le _ _).trans (by push_cast; gcongr; exact_mod_cast hs2))
    (fun j k ↦ modelMean_mul_add_ge hs2 hs j k)
  refine ⟨c / s, fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hc) (ε * s) (by positivity)
  filter_upwards [eventually_ge_atTop (s * K)] with n hn heven
  obtain ⟨k, rfl⟩ := hdvd n heven
  have hk := hK k (Nat.le_of_mul_le_mul_left hn hs0)
  rw [Real.dist_eq] at hk
  have : modelMean d (s * k) / ((s * k : ℕ) : ℝ) - c / s =
      (modelMean d (s * k) / k - c) / s := by
    push_cast
    rw [sub_div, div_div, mul_comm (s : ℝ)]
  rw [this, abs_div, abs_of_pos hs', div_le_iff₀ hs']
  exact hk.le

end Model

/-! ### Concentration -/

section Concentration

private lemma expect_sub_sq {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (a : ℝ) :
    𝔼 i, (f i - a) ^ 2 = 𝔼 i, (f i - 𝔼 j, f j) ^ 2 + (𝔼 j, f j - a) ^ 2 := by
  set μ := 𝔼 j, f j with hμ
  have h : ∀ i, (f i - a) ^ 2 = (f i - μ) ^ 2 + 2 * (μ - a) * (f i - μ) + (μ - a) ^ 2 :=
    fun i ↦ by ring
  simp_rw [h]
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect, expect_sub_distrib,
    Fintype.expect_const, Fintype.expect_const, ← hμ]
  ring

private lemma expect_perm_succ {N : ℕ} (F : Perm (Fin (N + 1)) → ℝ) :
    𝔼 σ, F σ = 𝔼 p : Fin (N + 1), 𝔼 e : Perm (Fin N), F (Perm.decomposeFin.symm (p, e)) := by
  rw [← expect_product (f := fun x ↦ F (Perm.decomposeFin.symm x)), univ_product_univ]
  exact (Fintype.expect_equiv Perm.decomposeFin.symm _ _ fun _ ↦ rfl).symm

private lemma variance_perm_fin {c : ℝ} (N : ℕ) : ∀ F : Perm (Fin N) → ℝ,
    (∀ i j σ, |F (swap i j * σ) - F σ| ≤ c) →
      𝔼 σ, (F σ - 𝔼 τ, F τ) ^ 2 ≤ c ^ 2 * N := by
  induction N with
  | zero =>
    intro F _
    refine expect_le univ_nonempty fun σ _ ↦ ?_
    have : 𝔼 τ, F τ = F σ := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_unique, Subsingleton.elim σ default]
      simp
    rw [this]; simp
  | succ N ih =>
    intro F hF
    set G : Fin (N + 1) → Perm (Fin N) → ℝ := fun p e ↦ F (Perm.decomposeFin.symm (p, e)) with hG
    have hsymm : ∀ p e, Perm.decomposeFin.symm (p, e) =
        swap 0 p * Perm.decomposeFin.symm ((0 : Fin (N + 1)), e) := by
      intro p e
      ext x
      refine Fin.cases ?_ (fun x ↦ ?_) x <;>
        simp [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ]
    have hswap : ∀ (p : Fin (N + 1)) (i j : Fin N) (e : Perm (Fin N)),
        Perm.decomposeFin.symm (p, swap i j * e) =
          swap (swap 0 p i.succ) (swap 0 p j.succ) * Perm.decomposeFin.symm (p, e) := by
      intro p i j e
      rw [hsymm p e, ← mul_assoc, ← mul_swap_eq_swap_mul, mul_assoc, hsymm p]
      congr 1
      ext x
      refine Fin.cases ?_ (fun x ↦ ?_) x
      · simp only [Perm.decomposeFin_symm_apply_zero, Perm.mul_apply]
        rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
      · simp only [Perm.decomposeFin_symm_apply_succ, Perm.mul_apply, swap_self, refl_apply]
        rw [← (Fin.succ_injective _).map_swap]
    have hGlip : ∀ p i j e, |G p (swap i j * e) - G p e| ≤ c := by
      intro p i j e
      simp only [hG, hswap]
      exact hF _ _ _
    have hG0 : ∀ p e, |G p e - G 0 e| ≤ c := by
      intro p e
      simp only [hG]
      rw [hsymm p e]
      exact hF _ _ _
    have hmean : ∀ p, (𝔼 e, G p e - 𝔼 e, G 0 e) ^ 2 ≤ c ^ 2 := by
      intro p
      rw [← expect_sub_distrib]
      refine sq_le_sq' ?_ ?_
      · exact le_expect univ_nonempty fun e _ ↦ (abs_le.1 (hG0 p e)).1
      · exact expect_le univ_nonempty fun e _ ↦ (abs_le.1 (hG0 p e)).2
    have h1 := expect_sub_sq F (𝔼 e, G 0 e)
    have h2 : 𝔼 σ, (F σ - 𝔼 e, G 0 e) ^ 2 ≤ c ^ 2 * N + c ^ 2 := by
      rw [expect_perm_succ fun σ ↦ (F σ - 𝔼 e, G 0 e) ^ 2]
      refine expect_le univ_nonempty fun p _ ↦ ?_
      change 𝔼 e, (G p e - 𝔼 e, G 0 e) ^ 2 ≤ _
      rw [expect_sub_sq]
      exact add_le_add (ih (G p) (hGlip p)) (hmean p)
    push_cast
    nlinarith [sq_nonneg (𝔼 j, F j - 𝔼 e, G 0 e)]

variable {V H : Type*} [Fintype V] [Fintype H] [DecidableEq H]

/-- A function of a uniformly random permutation of `H` that changes by at most `c` when the
permutation is composed on the left with a transposition has variance at most `c ^ 2 * |H|`. -/
private lemma variance_perm {c : ℝ} (F : Perm H → ℝ)
    (hF : ∀ i j σ, |F (swap i j * σ) - F σ| ≤ c) :
    𝔼 σ, (F σ - 𝔼 τ, F τ) ^ 2 ≤ c ^ 2 * Fintype.card H := by
  set e : Fin (Fintype.card H) ≃ H := (Fintype.equivFin H).symm
  have h := variance_perm_fin (Fintype.card H) (fun σ ↦ F (e.permCongr σ)) fun i j σ ↦ by
    have : e.permCongr (swap i j * σ) = swap (e i) (e j) * e.permCongr σ := by
      ext x
      simp only [permCongr_apply, Perm.mul_apply]
      rw [← e.injective.map_swap]
    rw [this]
    exact hF _ _ _
  have h1 : 𝔼 τ, F (e.permCongr τ) = 𝔼 τ, F τ :=
    Fintype.expect_equiv e.permCongr _ _ fun _ ↦ rfl
  rw [h1] at h
  refine le_trans (le_of_eq ?_) h
  exact (Fintype.expect_equiv e.permCongr _ _ fun _ ↦ rfl).symm

private lemma variance_indepMax_le (v : H → V) :
    𝔼 f ∈ pairings H, ((indepMax v f : ℝ) - pairingMean v) ^ 2 ≤ 4 * Fintype.card H := by
  rcases (pairings H).eq_empty_or_nonempty with h | ⟨g, hg⟩
  · simp [h]
  have hg' := mem_pairings.1 hg
  rw [← expect_conj (fun f ↦ ((indepMax v f : ℝ) - pairingMean v) ^ 2) hg']
  have h1 := variance_perm (c := 2) (fun σ ↦ (indepMax v (σ * g * σ⁻¹) : ℝ)) fun i j σ ↦ by
    have : swap i j * σ * g * (swap i j * σ)⁻¹ = swap i j * (σ * g * σ⁻¹) * (swap i j)⁻¹ := by
      simp [mul_assoc]
    rw [this, indepMax_conj v (σ * g * σ⁻¹)]
    exact abs_indepMax_comp_swap_sub_le _ _ _ _
  rw [expect_conj (fun f ↦ (indepMax v f : ℝ)) hg'] at h1
  norm_num at h1
  exact h1

/-- A bound for the number of complete pairings whose `indepMax` differs from the mean by more
than `t`. -/
private lemma card_deviation_le (v : H → V) {t : ℝ} (ht : 0 < t) :
    (#{f ∈ pairings H | t < |(indepMax v f : ℝ) - pairingMean v|} : ℝ) * t ^ 2 ≤
      4 * Fintype.card H * #(pairings H) := by
  have h1 := variance_indepMax_le v
  rcases (pairings H).eq_empty_or_nonempty with h | h
  · simp [h]
  have hpos : (0 : ℝ) < #(pairings H) := by exact_mod_cast h.card_pos
  rw [expect_eq_sum_div_card, div_le_iff₀ hpos] at h1
  refine le_trans ?_ h1
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun f hf ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
  rw [← sq_abs ((indepMax v f : ℝ) - pairingMean v)]
  exact pow_le_pow_left₀ ht.le (mem_filter.1 hf).2.le 2

end Concentration

/-! ### Pairings without loops and parallel pairs -/

section Simple

variable {V H : Type*}

/-- The half-edge `h` lies in a loop of `f` or in one of several parallel pairs of `f`. -/
private def IsBad (v : H → V) (f : Perm H) (h : H) : Prop :=
  v (f h) = v h ∨ ∃ k, k ≠ h ∧ v k = v h ∧ v (f k) = v (f h)

private lemma IsBad.apply {v : H → V} {f : Perm H} (hf : ∀ h, f (f h) = h) {h : H}
    (hb : IsBad v f h) : IsBad v f (f h) := by
  rcases hb with hb | ⟨k, hk, h1, h2⟩
  · exact Or.inl (by rw [hf, hb])
  · exact Or.inr ⟨f k, f.injective.ne hk, h2, by rw [hf, hf, h1]⟩

variable [DecidableEq H]

/-- The pairing `f` with `b` and `c` exchanged. -/
private def exchange (b c : H) (f : Perm H) : Perm H := swap b c * f * (swap b c)⁻¹

private lemma exchange_apply (b c : H) (f : Perm H) (x : H) :
    exchange b c f x = swap b c (f (swap b c x)) := by
  simp [exchange]

private lemma exchange_exchange (b c : H) (f : Perm H) :
    exchange b c (exchange b c f) = f := by
  ext x; simp [exchange_apply]

section Exchange

variable {v : H → V} {f : Perm H} (hf : IsPairing f) {b c : H} (hcb : v c ≠ v b)
  (hch : v c ≠ v (f b))
include hf hcb hch

private lemma exchange_values : exchange b c f b = f c ∧ exchange b c f c = f b ∧
    exchange b c f (f b) = c ∧ exchange b c f (f c) = b ∧
    ∀ x, x ≠ b → x ≠ c → x ≠ f b → x ≠ f c → exchange b c f x = f x := by
  have h1 : c ≠ b := fun h ↦ hcb (by rw [h])
  have h2 : c ≠ f b := fun h ↦ hch (by rw [← h])
  have h3 : f c ≠ b := fun h ↦ h2 (by rw [← h, hf.1])
  refine ⟨?_, ?_, ?_, ?_, fun x hxb hxc hxh hxe ↦ ?_⟩
  · rw [exchange_apply, swap_apply_left, swap_apply_of_ne_of_ne h3 (hf.2 c)]
  · rw [exchange_apply, swap_apply_right, swap_apply_of_ne_of_ne (hf.2 b) h2.symm]
  · rw [exchange_apply, swap_apply_of_ne_of_ne (hf.2 b) h2.symm, hf.1, swap_apply_left]
  · rw [exchange_apply, swap_apply_of_ne_of_ne h3 (hf.2 c), hf.1, swap_apply_right]
  · rw [exchange_apply, swap_apply_of_ne_of_ne hxb hxc, swap_apply_of_ne_of_ne]
    · exact fun h ↦ hxh (by rw [← h, hf.1])
    · exact fun h ↦ hxe (by rw [← h, hf.1])

private lemma near_of_isBad (hb : IsBad v f b) :
    v b = v (exchange b c f c) ∨
      ∃ x, v x = v (exchange b c f c) ∧ v (exchange b c f x) = v b := by
  obtain ⟨-, h2, -, -, -⟩ := exchange_values hf hcb hch
  rw [h2]
  rcases hb with hb | ⟨k, hk, h1, h1'⟩
  · exact Or.inl hb.symm
  · by_cases hkb : f k = b
    · exact Or.inl (by rw [← h1', hkb])
    refine Or.inr ⟨f k, h1', ?_⟩
    have hkc : k ≠ c := fun h ↦ hcb (by rw [← h, h1])
    rw [exchange_apply, swap_apply_of_ne_of_ne hkb (fun h ↦ hch (by rw [← h, h1'])), hf.1,
      swap_apply_of_ne_of_ne hk hkc, h1]

end Exchange

/-- The half-edge `c` and its partner lie at two different vertices, which are neither the
vertices of `b` and its partner nor joined to one of these by a pair of `f`. -/
private def IsFar (v : H → V) (f : Perm H) (b c : H) : Prop :=
  v c ≠ v b ∧ v c ≠ v (f b) ∧ v (f c) ≠ v b ∧ v (f c) ≠ v (f b) ∧ v (f c) ≠ v c ∧
    ∀ x, v x = v b ∨ v x = v (f b) → v (f x) ≠ v c ∧ v (f x) ≠ v (f c)

/-- Exchanging `b` with a half-edge `c` that is far from it creates no new bad half-edge, and `b`
is no longer bad afterwards. -/
private lemma isBad_of_isBad_exchange {v : H → V} {f : Perm H} (hf : IsPairing f) {b c x : H}
    (hfar : IsFar v f b c) (hx : IsBad v (exchange b c f) x) : IsBad v f x ∧ x ≠ b := by
  obtain ⟨hcb, hch, heb, heh, hc, hadj⟩ := hfar
  obtain ⟨h1, h2, h3, h4, h5⟩ := exchange_values hf hcb hch
  have hinv : ∀ y, exchange b c f (exchange b c f y) = y := (hf.conj (swap b c)).1
  have ne_of {y z : H} (h : v y ≠ v z) : y ≠ z := fun h' ↦ h (by rw [h'])
  have hA : ¬IsBad v (exchange b c f) b := by
    rintro (h | ⟨k, hk, hk1, hk2⟩)
    · exact heb (by rw [← h, h1])
    · rw [h1] at hk2
      by_cases hkh : k = f b
      · rw [hkh, h3] at hk2; exact hc hk2.symm
      · rw [h5 k hk (ne_of (by rw [hk1]; exact hcb.symm)) hkh
          (ne_of (by rw [hk1]; exact heb.symm))] at hk2
        exact (hadj k (Or.inl hk1)).2 hk2
  have hB : ¬IsBad v (exchange b c f) (f b) := by
    rintro (h | ⟨k, hk, hk1, hk2⟩)
    · exact hch (by rw [← h, h3])
    · rw [h3] at hk2
      by_cases hkb : k = b
      · rw [hkb, h1] at hk2; exact hc hk2
      · rw [h5 k hkb (ne_of (by rw [hk1]; exact hch.symm)) hk
          (ne_of (by rw [hk1]; exact heh.symm))] at hk2
        exact (hadj k (Or.inr hk1)).1 hk2
  have hC : ¬IsBad v (exchange b c f) c := fun h ↦ hB (by simpa [h2] using h.apply hinv)
  have hE : ¬IsBad v (exchange b c f) (f c) := fun h ↦ hA (by simpa [h4] using h.apply hinv)
  have hxb : x ≠ b := fun h ↦ hA (h ▸ hx)
  have hxc : x ≠ c := fun h ↦ hC (h ▸ hx)
  have hxh : x ≠ f b := fun h ↦ hB (h ▸ hx)
  have hxe : x ≠ f c := fun h ↦ hE (h ▸ hx)
  refine ⟨?_, hxb⟩
  rcases hx with h | ⟨k, hk, hk1, hk2⟩
  · exact Or.inl (by rwa [h5 x hxb hxc hxh hxe] at h)
  · have hk' : IsBad v (exchange b c f) k := Or.inr ⟨x, hk.symm, hk1.symm, hk2.symm⟩
    have hkb : k ≠ b := fun h ↦ hA (h ▸ hk')
    have hkc : k ≠ c := fun h ↦ hC (h ▸ hk')
    have hkh : k ≠ f b := fun h ↦ hB (h ▸ hk')
    have hke : k ≠ f c := fun h ↦ hE (h ▸ hk')
    rw [h5 x hxb hxc hxh hxe, h5 k hkb hkc hkh hke] at hk2
    exact Or.inr ⟨k, hk, hk1, hk2⟩

variable [Fintype H]

/-- Counting pairings with a marked exchange, before and after the exchange. -/
private lemma sum_card_exchange_le {p q : Perm H → H → H → Prop}
    [∀ f b c, Decidable (p f b c)] [∀ f b c, Decidable (q f b c)]
    (h : ∀ f ∈ pairings H, ∀ b c, p f b c → q (exchange b c f) b c) :
    ∑ f ∈ pairings H, #{x : H × H | p f x.1 x.2} ≤
      ∑ f ∈ pairings H, #{x : H × H | q f x.1 x.2} := by
  simp_rw [card_filter]
  rw [sum_comm, sum_comm (s := pairings H)]
  refine sum_le_sum fun x _ ↦ ?_
  have : ∑ f ∈ pairings H, (if q f x.1 x.2 then 1 else 0) =
      ∑ f ∈ pairings H, if q (exchange x.1 x.2 f) x.1 x.2 then 1 else 0 := by
    refine sum_nbij' (exchange x.1 x.2) (exchange x.1 x.2) ?_ ?_ ?_ ?_ ?_
    · exact fun f hf ↦ mem_pairings.2 ((mem_pairings.1 hf).conj _)
    · exact fun f hf ↦ mem_pairings.2 ((mem_pairings.1 hf).conj _)
    · exact fun f _ ↦ exchange_exchange _ _ _
    · exact fun f _ ↦ exchange_exchange _ _ _
    · intro f _; rw [exchange_exchange]
  rw [this]
  refine sum_le_sum fun f hf ↦ ?_
  by_cases hp : p f x.1 x.2
  · simp [hp, h f hf _ _ hp]
  · simp [hp]

section Count

variable [DecidableEq V] {v : H → V} {d : ℕ} (hd : ∀ u, #{h | v h = u} ≤ d)
include hd

omit [DecidableEq H] in
open scoped Classical in
private lemma card_near_le (g : Perm H) (u : V) :
    #{b | v b = u ∨ ∃ x, v x = u ∧ v (g x) = v b} ≤ d * (d + 1) := by
  have hsub : ({b | v b = u ∨ ∃ x, v x = u ∧ v (g x) = v b} : Finset H) ⊆
      ({b | v b = u} : Finset H) ∪
        ({x | v x = u} : Finset H).biUnion fun x ↦ ({b | v b = v (g x)} : Finset H) := by
    intro b hb
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion] at hb ⊢
    exact hb.imp id fun ⟨x, h1, h2⟩ ↦ ⟨x, h1, h2.symm⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ d + d * d := (card_union_le _ _).trans
      (add_le_add (hd u) ((card_biUnion_le_card_mul _ _ d fun x _ ↦ hd _).trans
        (Nat.mul_le_mul_right d (hd u))))
    _ = _ := by ring

open scoped Classical in
private lemma sum_card_isBad_mul_le {P Q : Perm H → Prop} {F : Perm H → H → H → Prop} {m : ℕ}
    [DecidablePred P] [DecidablePred Q] [∀ f b c, Decidable (F f b c)]
    (hm : ∀ f, P f → ∀ b, m ≤ #{c | F f b c})
    (hF : ∀ f b c, F f b c → v c ≠ v b ∧ v c ≠ v (f b))
    (hQ : ∀ f ∈ pairings H, ∀ b c, P f → IsBad v f b → F f b c → Q (exchange b c f)) :
    (∑ f ∈ pairings H with P f, #{b | IsBad v f b}) * m ≤
      #{g ∈ pairings H | Q g} * (Fintype.card H * (d * (d + 1))) := by
  have key : ∑ f ∈ pairings H, #{x : H × H | P f ∧ IsBad v f x.1 ∧ F f x.1 x.2} ≤
      ∑ g ∈ pairings H, #{x : H × H | Q g ∧
        (v x.1 = v (g x.2) ∨ ∃ y, v y = v (g x.2) ∧ v (g y) = v x.1)} :=
    sum_card_exchange_le (p := fun f b c ↦ P f ∧ IsBad v f b ∧ F f b c)
      (q := fun g b c ↦ Q g ∧ (v b = v (g c) ∨ ∃ y, v y = v (g c) ∧ v (g y) = v b))
      fun f hf b c h ↦ ⟨hQ f hf b c h.1 h.2.1 h.2.2, near_of_isBad (mem_pairings.1 hf)
        (hF f b c h.2.2).1 (hF f b c h.2.2).2 h.2.1⟩
  rw [sum_mul, sum_filter]
  refine (sum_le_sum fun f _ ↦ ?_).trans (key.trans ?_)
  · split_ifs with hP
    · have h1 : #{x : H × H | P f ∧ IsBad v f x.1 ∧ F f x.1 x.2} =
          ∑ b with IsBad v f b, #{c | F f b c} := by
        simp_rw [card_filter, Fintype.sum_prod_type, sum_filter]
        refine sum_congr rfl fun b _ ↦ ?_
        by_cases hb : IsBad v f b <;> simp [hb, hP]
      rw [h1, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun b _ ↦ hm f hP b
    · exact Nat.zero_le _
  · rw [← smul_eq_mul, ← sum_const, sum_filter]
    refine sum_le_sum fun g _ ↦ ?_
    split_ifs with hQg
    · have h1 : #{x : H × H | Q g ∧
          (v x.1 = v (g x.2) ∨ ∃ y, v y = v (g x.2) ∧ v (g y) = v x.1)} =
          ∑ c, #{b | v b = v (g c) ∨ ∃ y, v y = v (g c) ∧ v (g y) = v b} := by
        simp_rw [card_filter, Fintype.sum_prod_type_right]
        simp [hQg]
      rw [h1, ← smul_eq_mul, ← card_univ, ← sum_const]
      exact sum_le_sum fun c _ ↦ card_near_le hd g _
    · simp [hQg]

omit [DecidableEq H] in
open scoped Classical in
private lemma card_not_isFar_le (f : Perm H) (b : H) :
    #{c | ¬IsFar v f b c} ≤ #{h | IsBad v f h} + 4 * (d * (d + 1)) := by
  set S : V → Finset H := fun u ↦ {c | v c = u ∨ ∃ x, v x = u ∧ v (f x) = v c} with hS
  have hS1 : ∀ u, #(S u) ≤ d * (d + 1) := fun u ↦ card_near_le hd f u
  have hS2 : ∀ u, #({c | f c ∈ S u} : Finset H) ≤ d * (d + 1) := fun u ↦
    (card_le_card_of_injOn f (fun c hc ↦ (mem_filter.1 hc).2) f.injective.injOn).trans (hS1 u)
  have hsub : ({c | ¬IsFar v f b c} : Finset H) ⊆
      ({h | IsBad v f h} : Finset H) ∪ ((S (v b) ∪ S (v (f b))) ∪
        (({c | f c ∈ S (v b)} : Finset H) ∪ ({c | f c ∈ S (v (f b))} : Finset H))) := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and, mem_union, hS] at hc ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, ⟨⟨h2, h3⟩, h4, h5⟩, ⟨h6, h7⟩, h8, h9⟩ := hcon
    refine hc ⟨h2, h4, h6, h8, fun h ↦ h1 (Or.inl h), ?_⟩
    rintro x (hx | hx)
    · exact ⟨h3 x hx, h7 x hx⟩
    · exact ⟨h5 x hx, h9 x hx⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  have h1 := (card_union_le (S (v b)) (S (v (f b)))).trans (add_le_add (hS1 _) (hS1 _))
  have h2 := (card_union_le ({c | f c ∈ S (v b)} : Finset H)
    ({c | f c ∈ S (v (f b))} : Finset H)).trans (add_le_add (hS2 _) (hS2 _))
  refine (card_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

open scoped Classical in
/-- A bound for the average number of bad half-edges when every vertex has at most `d`
half-edges. -/
private lemma sum_card_isBad_le :
    (∑ f ∈ pairings H, #{h | IsBad v f h}) * (Fintype.card H - 2 * d) ≤
      #(pairings H) * (Fintype.card H * (d * (d + 1))) := by
  have key := sum_card_isBad_mul_le hd (P := fun _ ↦ True) (Q := fun _ ↦ True)
    (F := fun f b c ↦ v c ≠ v b ∧ v c ≠ v (f b)) (m := Fintype.card H - 2 * d) ?_
    (fun _ _ _ h ↦ h) fun _ _ _ _ _ _ _ ↦ trivial
  · simpa only [filter_true] using key
  intro f _ b
  have h2 : #{c | ¬(v c ≠ v b ∧ v c ≠ v (f b))} ≤ 2 * d := by
    calc _ ≤ #(({c | v c = v b} : Finset H) ∪ ({c | v c = v (f b)} : Finset H)) := by
          refine card_le_card fun c hc ↦ ?_
          simp only [mem_filter, mem_univ, true_and, mem_union] at hc ⊢
          tauto
      _ ≤ d + d := (card_union_le _ _).trans (add_le_add (hd _) (hd _))
      _ = 2 * d := by ring
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset H))
    (fun c ↦ v c ≠ v b ∧ v c ≠ v (f b))
  rw [card_univ] at h3
  omega

open scoped Classical in
/-- A bound for the number of complete pairings with exactly `j > 0` bad half-edges in terms of the
number of those with fewer, when every vertex has at most `d` half-edges. -/
private lemma card_isBad_eq_mul_le {j : ℕ} (hj : 0 < j) :
    #{f ∈ pairings H | #{h | IsBad v f h} = j} *
        (Fintype.card H - (j + 4 * (d * (d + 1)))) ≤
      #{f ∈ pairings H | #{h | IsBad v f h} < j} * (Fintype.card H * (d * (d + 1))) := by
  have key := sum_card_isBad_mul_le hd (P := fun f ↦ #{h | IsBad v f h} = j)
    (Q := fun g ↦ #{h | IsBad v g h} < j) (F := IsFar v)
    (m := Fintype.card H - (j + 4 * (d * (d + 1)))) ?_ (fun _ _ _ h ↦ ⟨h.1, h.2.1⟩) ?_
  · refine le_trans (Nat.mul_le_mul_right _ ?_) key
    rw [card_eq_sum_ones]
    exact sum_le_sum fun f hf ↦ by rw [(mem_filter.1 hf).2]; exact hj
  · intro f hf b
    have h1 := card_not_isFar_le hd f b
    have h2 : #{c | IsFar v f b c} + #{c | ¬IsFar v f b c} = Fintype.card H := by
      rw [← card_univ]
      exact card_filter_add_card_filter_not (s := (univ : Finset H)) fun c ↦ IsFar v f b c
    rw [hf] at h1
    omega
  · rintro f hf b c rfl hb hfar
    have hf' := mem_pairings.1 hf
    refine card_lt_card ⟨fun x hx ↦ mem_filter.2 ⟨mem_univ x,
      (isBad_of_isBad_exchange hf' hfar (mem_filter.1 hx).2).1⟩, fun hsub ↦ ?_⟩
    exact (isBad_of_isBad_exchange hf' hfar
      (mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ b, hb⟩))).2).2 rfl

open scoped Classical in
/-- If every vertex has at most `d` half-edges and there are at least `16 * d * (d + 1)` of them,
then the pairings without loops and parallel pairs make up a positive proportion, bounded below in
terms of `d` alone, of all complete pairings. -/
private lemma card_pairings_le_mul (hN : 16 * (d * (d + 1)) ≤ Fintype.card H) :
    #(pairings H) ≤ 2 * (1 + 2 * (d * (d + 1))) ^ (4 * (d * (d + 1))) *
      #{f ∈ pairings H | ∀ h, ¬IsBad v f h} := by
  rcases isEmpty_or_nonempty H with hH | hH
  · have : ({f ∈ pairings H | ∀ h, ¬IsBad v f h} : Finset (Perm H)) = pairings H :=
      filter_true_of_mem fun f _ h ↦ isEmptyElim h
    rw [this]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hNpos : 0 < Fintype.card H := Fintype.card_pos
  set C := d * (d + 1) with hC
  have hdC : d ≤ C := by rw [hC]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
  set B : Perm H → ℕ := fun f ↦ #{h | IsBad v f h} with hB
  have step : ∀ j, 0 < j → j ≤ 4 * C →
      #{f ∈ pairings H | B f < j + 1} ≤ (1 + 2 * C) * #{f ∈ pairings H | B f < j} := by
    intro j hj hjC
    have h1 : #{f ∈ pairings H | B f = j} * (Fintype.card H - (j + 4 * C)) ≤
      #{f ∈ pairings H | B f < j} * (Fintype.card H * C) := card_isBad_eq_mul_le hd hj
    have h2 : #{f ∈ pairings H | B f = j} ≤ 2 * C * #{f ∈ pairings H | B f < j} := by
      refine Nat.le_of_mul_le_mul_right (c := Fintype.card H) ?_ hNpos
      calc #{f ∈ pairings H | B f = j} * Fintype.card H
          ≤ #{f ∈ pairings H | B f = j} * (2 * (Fintype.card H - (j + 4 * C))) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (#{f ∈ pairings H | B f = j} * (Fintype.card H - (j + 4 * C))) := by ring
        _ ≤ 2 * (#{f ∈ pairings H | B f < j} * (Fintype.card H * C)) :=
            Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    have h3 : ({f ∈ pairings H | B f < j + 1} : Finset (Perm H)) =
        ({f ∈ pairings H | B f < j} : Finset (Perm H)) ∪ ({f ∈ pairings H | B f = j} :
          Finset (Perm H)) := by
      rw [← filter_or]
      exact filter_congr fun f _ ↦ Nat.lt_succ_iff_lt_or_eq
    rw [h3]
    refine (card_union_le _ _).trans ((Nat.add_le_add_left h2 _).trans (le_of_eq ?_))
    ring
  have iter : ∀ j, j ≤ 4 * C → #{f ∈ pairings H | B f < j + 1} ≤
      (1 + 2 * C) ^ j * #{f ∈ pairings H | B f < 1} := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      refine (step (j + 1) (by omega) hj).trans ((Nat.mul_le_mul_left _ (ih (by omega))).trans
        (le_of_eq ?_))
      ring
  have hmarkov : 2 * #{f ∈ pairings H | ¬B f < 4 * C + 1} ≤ #(pairings H) := by
    have h1 : (∑ f ∈ pairings H, B f) * (Fintype.card H - 2 * d) ≤
      #(pairings H) * (Fintype.card H * C) := sum_card_isBad_le hd
    have h2 : ∑ f ∈ pairings H, B f ≤ 2 * C * #(pairings H) := by
      refine Nat.le_of_mul_le_mul_right (c := Fintype.card H) ?_ hNpos
      calc (∑ f ∈ pairings H, B f) * Fintype.card H
          ≤ (∑ f ∈ pairings H, B f) * (2 * (Fintype.card H - 2 * d)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 * ((∑ f ∈ pairings H, B f) * (Fintype.card H - 2 * d)) := by ring
        _ ≤ 2 * (#(pairings H) * (Fintype.card H * C)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    have h3 : #{f ∈ pairings H | ¬B f < 4 * C + 1} * (4 * C + 1) ≤ ∑ f ∈ pairings H, B f := by
      rw [← smul_eq_mul, ← sum_const, sum_filter]
      refine sum_le_sum fun f _ ↦ ?_
      by_cases h : B f < 4 * C + 1
      · simp [h]
      · simpa [h] using Nat.succ_le_of_lt (by omega : 4 * C < B f)
    refine Nat.le_of_mul_le_mul_right (c := 4 * C + 1) ?_ (Nat.succ_pos _)
    calc 2 * #{f ∈ pairings H | ¬B f < 4 * C + 1} * (4 * C + 1)
        = 2 * (#{f ∈ pairings H | ¬B f < 4 * C + 1} * (4 * C + 1)) := by ring
      _ ≤ 2 * (2 * C * #(pairings H)) := Nat.mul_le_mul_left _ (h3.trans h2)
      _ = #(pairings H) * (4 * C) := by ring
      _ ≤ #(pairings H) * (4 * C + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hsplit := card_filter_add_card_filter_not (s := pairings H) (fun f ↦ B f < 4 * C + 1)
  have h1 := iter (4 * C) le_rfl
  have h2 : ({f ∈ pairings H | B f < 1} : Finset (Perm H)) =
      ({f ∈ pairings H | ∀ h, ¬IsBad v f h} : Finset (Perm H)) := by
    refine filter_congr fun f _ ↦ ?_
    rw [Nat.lt_one_iff, hB, card_eq_zero, filter_eq_empty_iff]
    simp
  rw [h2] at h1
  rw [mul_assoc]
  omega

end Count

end Simple

/-! ### Regular graphs from pairings -/

section Regular

variable {n d : ℕ}

/-- The graph of a pairing of the half-edges: two vertices are adjacent when a half-edge at one is
paired with a half-edge at the other. -/
private def graphOf (f : Perm (Stub n d)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u w ↦ ∃ h, h.1 = u ∧ (f h).1 = w

private lemma graphOf_adj {f : Perm (Stub n d)} (hf : IsPairing f)
    (hs : ∀ h, ¬IsBad Sigma.fst f h) {u w : Fin n} :
    (graphOf f).Adj u w ↔ ∃ h, h.1 = u ∧ (f h).1 = w := by
  rw [graphOf, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | ⟨h, h1, h2⟩⟩
    · exact h
    · exact ⟨f h, h2, by rw [hf.1, h1]⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨fun h' ↦ hs h (Or.inl h'.symm), Or.inl ⟨h, rfl, rfl⟩⟩

private lemma indepMax_eq_indepNum {f : Perm (Stub n d)} (hf : IsPairing f)
    (hs : ∀ h, ¬IsBad Sigma.fst f h) :
    indepMax (Sigma.fst : Stub n d → Fin n) f = (graphOf f).indepNum := by
  have key : ∀ S : Finset (Fin n), Indep Sigma.fst f S ↔ (graphOf f).IsIndepSet S := by
    intro S
    constructor
    · intro hS u hu w hw _ hadj
      obtain ⟨x, rfl, rfl⟩ := (graphOf_adj hf hs).1 hadj
      exact hS x (hf.2 x) ⟨hu, hw⟩
    · intro hS x _ hx
      have hadj : (graphOf f).Adj x.1 (f x).1 := (graphOf_adj hf hs).2 ⟨x, rfl, rfl⟩
      exact hS hx.1 hx.2 hadj.ne hadj
  apply le_antisymm
  · obtain ⟨S, hS, hc⟩ := exists_indep (Sigma.fst : Stub n d → Fin n) f
    rw [← hc]
    exact ((key S).1 hS).card_le_indepNum
  · obtain ⟨S, hS⟩ := (graphOf f).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    exact ((key S).2 hS.isIndepSet).card_le

private lemma graphOf_eq_iff {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {f : Perm (Stub n d)}
    (hf : IsPairing f) : ((∀ h, ¬IsBad Sigma.fst f h) ∧ graphOf f = G) ↔
      ∀ i j, #{h : Stub n d | h.1 = i ∧ (f h).1 = j} = if G.Adj i j then 1 else 0 := by
  constructor
  · rintro ⟨hs, rfl⟩ i j
    split_ifs with hij
    · refine le_antisymm (card_le_one.2 fun x hx y hy ↦ ?_) (card_pos.2 ?_)
      · obtain ⟨hx1, hx2⟩ := (mem_filter.1 hx).2
        obtain ⟨hy1, hy2⟩ := (mem_filter.1 hy).2
        by_contra hne
        exact hs y (Or.inr ⟨x, hne, hx1.trans hy1.symm, hx2.trans hy2.symm⟩)
      · obtain ⟨h, hh⟩ := (graphOf_adj hf hs).1 hij
        exact ⟨h, mem_filter.2 ⟨mem_univ h, hh⟩⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      exact fun h _ hh ↦ hij ((graphOf_adj hf hs).2 ⟨h, hh⟩)
  · intro hA
    have hs : ∀ h, ¬IsBad Sigma.fst f h := by
      rintro h (h1 | ⟨k, hk, h1, h2⟩)
      · have := hA h.1 h.1
        rw [ite_eq_right G.irrefl, card_eq_zero, filter_eq_empty_iff] at this
        exact this (mem_univ h) ⟨rfl, h1⟩
      · have hle : #{x : Stub n d | x.1 = h.1 ∧ (f x).1 = (f h).1} ≤ 1 := by
          rw [hA]; split_ifs <;> simp
        exact hk (card_le_one.1 hle k (mem_filter.2 ⟨mem_univ k, h1, h2⟩) h
          (mem_filter.2 ⟨mem_univ h, rfl, rfl⟩))
    refine ⟨hs, ?_⟩
    ext i j
    rw [graphOf_adj hf hs]
    have := hA i j
    constructor
    · rintro ⟨h, hh⟩
      by_contra hij
      rw [ite_eq_right hij, card_eq_zero, filter_eq_empty_iff] at this
      exact this (mem_univ h) hh
    · intro hij
      rw [ite_eq_left hij] at this
      obtain ⟨h, hh⟩ := card_pos.1 (this ▸ one_pos)
      exact ⟨h, (mem_filter.1 hh).2⟩

private lemma card_stub_fst (u : Fin n) : #{h : Stub n d | h.1 = u} = d := by
  rw [card_filter, Fintype.sum_sigma]
  simp [apply_ite card]

private lemma graphOf_isRegular {f : Perm (Stub n d)} (hf : IsPairing f)
    (hs : ∀ h, ¬IsBad Sigma.fst f h) [(graphOf f).LocallyFinite] :
    (graphOf f).IsRegularOfDegree d := by
  classical
  intro u
  have h1 := (graphOf_eq_iff hf).1 ⟨hs, rfl⟩
  refine Eq.trans ?_ (card_stub_fst (d := d) u)
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    card_eq_sum_card_fiberwise (f := fun h : Stub n d ↦ (f h).1) (t := univ)
      fun _ _ ↦ mem_univ _]
  simp_rw [filter_filter, h1]
  rw [← card_filter]
  congr 1
  ext w
  simp

open MathlibExt.GraphTheory.UndirectedConfigurationModelWanted in
/-- Every `d`-regular graph on `n` vertices is the graph of exactly `d! ^ n` complete pairings
without loops and parallel pairs. -/
private lemma card_graphOf_eq [NeZero n] {G : SimpleGraph (Fin n)} [G.LocallyFinite]
    (hG : G.IsRegularOfDegree d) [DecidablePred fun f : Perm (Stub n d) ↦
      (∀ h, ¬IsBad Sigma.fst f h) ∧ graphOf f = G] :
    #{f ∈ pairings (Stub n d) | (∀ h, ¬IsBad Sigma.fst f h) ∧ graphOf f = G} =
      d.factorial ^ n := by
  classical
  have hsize : ∑ _i : Fin n, d = 2 * #G.edgeFinset := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact sum_congr rfl fun u _ ↦ by convert (hG u).symm
  have key := (configurationModel_simple_mass (fun _ : Fin n ↦ d) _ hsize
    (fun i j ↦ if G.Adj i j then 1 else 0) (fun i j ↦ by simp [G.adj_comm])
    (fun i ↦ by
      rw [← hG i, ← SimpleGraph.card_neighborFinset_eq_degree, ← card_filter]
      congr 1; ext; simp)
    (fun i ↦ by simp) (fun i j ↦ by split_ifs <;> simp)).1
  rw [prod_const, card_univ, Fintype.card_fin] at key
  rw [← key]
  symm
  refine card_bij (fun σ _ ↦ σ.1) (fun σ hσ ↦ ?_) (fun σ _ τ _ h ↦ Subtype.ext h) fun f hf ↦ ?_
  · have hf : IsPairing σ.1 := ⟨fun h ↦ (σ.2 h).2, fun h ↦ (σ.2 h).1⟩
    exact mem_filter.2 ⟨mem_pairings.2 hf, (graphOf_eq_iff hf).2 fun i j ↦
      congrFun (congrFun (mem_filter.1 hσ).2 i) j⟩
  · obtain ⟨h1, h2⟩ := mem_filter.1 hf
    have hf := mem_pairings.1 h1
    exact ⟨⟨f, fun h ↦ ⟨hf.2 h, hf.1 h⟩⟩, mem_filter.2 ⟨mem_univ _, funext fun i ↦ funext fun j ↦
      (graphOf_eq_iff hf).1 h2 i j⟩, rfl⟩

open scoped Classical in
private lemma card_regularGraphs_mul [NeZero n] (Q : SimpleGraph (Fin n) → Prop) :
    #{G ∈ regularGraphs n d | Q G} * d.factorial ^ n =
      #{f ∈ pairings (Stub n d) | (∀ h, ¬IsBad Sigma.fst f h) ∧ Q (graphOf f)} := by
  have hmaps : Set.MapsTo graphOf
      (({f ∈ pairings (Stub n d) | (∀ h, ¬IsBad Sigma.fst f h) ∧ Q (graphOf f)} :
        Finset (Perm (Stub n d))) : Set (Perm (Stub n d)))
      (({G ∈ regularGraphs n d | Q G} : Finset (SimpleGraph (Fin n))) :
        Set (SimpleGraph (Fin n))) := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 hf)
    exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,
      graphOf_isRegular (mem_pairings.1 h1) h2⟩, h3⟩)
  rw [card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun G hG ↦ ?_
  obtain ⟨hG1, hG2⟩ := mem_filter.1 hG
  rw [← card_graphOf_eq (mem_filter.1 hG1).2, filter_filter]
  congr 1
  ext f
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, ⟨h2, h3 ▸ hG2⟩, h3⟩
  · rintro ⟨h1, ⟨h2, -⟩, h3⟩
    exact ⟨h1, h2, h3⟩

end Regular

/-! ### The deviation probability -/

section Deviation

private lemma ratioDeviationProb_nonneg (n d : ℕ) (c ε : ℝ) : 0 ≤ ratioDeviationProb n d c ε := by
  unfold ratioDeviationProb; positivity

/-- Let `d ≥ 1`, `n ≥ 16 * (d + 1)` and `ε > 0`. If `modelMean d n / n` is within `ε / 2` of `c`
when `n * d` is even, then the deviation probability is at most a constant, depending on `d` and
`ε` only, divided by `n`. -/
private lemma ratioDeviationProb_le {n d : ℕ} (hd : 1 ≤ d) (hn : 16 * (d + 1) ≤ n) {c ε : ℝ}
    (hε : 0 < ε) (hc : Even (n * d) → |modelMean d n / n - c| ≤ ε / 2) :
    ratioDeviationProb n d c ε ≤
      (2 * (1 + 2 * (d * (d + 1))) ^ (4 * (d * (d + 1))) : ℕ) * (16 * d / ε ^ 2) / n := by
  classical
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set K : ℕ := 2 * (1 + 2 * (d * (d + 1))) ^ (4 * (d * (d + 1)))
  have hrhs : 0 ≤ (K : ℝ) * (16 * d / ε ^ 2) / n := by positivity
  set v : Stub n d → Fin n := Sigma.fst
  set S : Finset (Perm (Stub n d)) := {f ∈ pairings (Stub n d) | ∀ h, ¬IsBad v f h} with hS
  set T : Finset (Perm (Stub n d)) := {f ∈ pairings (Stub n d) | (∀ h, ¬IsBad v f h) ∧
    ε < |((graphOf f).indepNum : ℝ) / n - c|} with hT
  have hprob : ratioDeviationProb n d c ε = (#T : ℝ) / #S := by
    have h1 : #(regularGraphs n d) * d.factorial ^ n = #S := by
      have := card_regularGraphs_mul (n := n) (d := d) fun _ ↦ True
      simp only [and_true, filter_true] at this
      rw [this, hS]
    have h2 : #{G ∈ regularGraphs n d | ε < |(G.indepNum : ℝ) / n - c|} * d.factorial ^ n =
        #T := by
      have := card_regularGraphs_mul (n := n) (d := d) fun G ↦ ε < |(G.indepNum : ℝ) / n - c|
      rw [hT]
      convert this
    have hfac : ((d.factorial : ℝ) ^ n) ≠ 0 := by positivity
    rw [← h1, ← h2]
    push_cast
    rw [mul_div_mul_right _ _ hfac]
    unfold ratioDeviationProb
    congr!
  rw [hprob]
  rcases (pairings (Stub n d)).eq_empty_or_nonempty with hP | ⟨g, hg⟩
  · have : #T = 0 := by rw [hT, hP]; simp
    simpa [this] using hrhs
  have hc' := hc (by simpa [card_stub] using (mem_pairings.1 hg).even_card)
  have hsimple : (#(pairings (Stub n d)) : ℝ) ≤ K * #S := by
    have h1 := card_pairings_le_mul (v := v) (fun u ↦ (card_stub_fst u).le) (by
      rw [card_stub]
      calc 16 * (d * (d + 1)) = 16 * (d + 1) * d := by ring
        _ ≤ n * d := Nat.mul_le_mul_right d hn)
    have h2 : #(pairings (Stub n d)) ≤ K * #S := by
      convert h1
    exact_mod_cast h2
  have hSpos : (0 : ℝ) < #S := by
    have h1 : (0 : ℝ) < #(pairings (Stub n d)) := by exact_mod_cast card_pos.2 ⟨g, hg⟩
    rcases (Nat.cast_nonneg (α := ℝ) #S).eq_or_lt with h | h
    · rw [← h, mul_zero] at hsimple
      linarith
    · exact h
  have hsub : #T ≤
      #{f ∈ pairings (Stub n d) | ε * n / 2 < |(indepMax v f : ℝ) - pairingMean v|} := by
    refine card_le_card fun f hf ↦ ?_
    obtain ⟨hf1, hf2, hf3⟩ := mem_filter.1 hf
    refine mem_filter.2 ⟨hf1, ?_⟩
    rw [← indepMax_eq_indepNum (mem_pairings.1 hf1) hf2] at hf3
    have h2 : ε / 2 < |(indepMax v f : ℝ) / n - modelMean d n / n| := by
      have h3 := abs_sub_le ((indepMax v f : ℝ) / n) (modelMean d n / n) c
      linarith
    rw [← sub_div, abs_div, abs_of_pos hn', lt_div_iff₀ hn'] at h2
    change ε * n / 2 < |(indepMax v f : ℝ) - modelMean d n|
    linarith
  have hcheb := card_deviation_le v (t := ε * n / 2) (by positivity)
  rw [card_stub] at hcheb
  rw [div_le_iff₀ hSpos]
  calc (#T : ℝ)
      ≤ (#{f ∈ pairings (Stub n d) | ε * n / 2 < |(indepMax v f : ℝ) - pairingMean v|} : ℝ) := by
        exact_mod_cast hsub
    _ ≤ 4 * ((n * d : ℕ) : ℝ) * #(pairings (Stub n d)) / (ε * n / 2) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        convert hcheb
    _ = 16 * d / ε ^ 2 / n * #(pairings (Stub n d)) := by push_cast; field_simp; ring
    _ ≤ 16 * d / ε ^ 2 / n * (K * #S) := by gcongr
    _ = _ := by ring

end Deviation

/-- **The independence ratio of random regular graphs converges.** For every integer $d \ge 1$
there is a real number $c$ such that, for every $\varepsilon > 0$, the probability that the
independence ratio $\alpha(G)/n$ of a uniformly random $d$-regular simple graph $G$ on the vertex
set $\{0, \dots, n - 1\}$ differs from $c$ by more than $\varepsilon$ tends to $0$ as
$n \to \infty$. Here $\alpha(G)$ is the independence number of $G$, the largest size of an
independent set of vertices, and the probability is taken to be $0$ for the $n$ with no
$d$-regular simple graph on $n$ vertices.

Source: M. Abért, Some questions (2010), Question 18 (B. Bollobás);
resolution: M. Bayati, D. Gamarnik and P. Tetali,
Combinatorial approach to the interpolation method and scaling limits in sparse random graphs, Ann.
Probab. 41 (2013), no. 3, 1803-1826, DOI 10.1214/12-AOP816, arXiv:0912.2444, Theorem 3: for every r
and every model of §2 (independent sets included, H(G) = size of a largest independent set) there is
H(r) with lim N^{-1} H(G(N, r)) = H(r) w.h.p. (N along Nr even); §1: G(N, r) is chosen uniformly
from the r-regular graphs on N nodes and the result resolves the question whether |I_N|/N converges
in probability; §2: results proved w.h.p. for the configuration model carry over to simple regular
graphs.
-/
public theorem independenceRatioConverges_holds : independenceRatioConverges := by
  intro d hd
  obtain ⟨c, hc⟩ := exists_modelMean_limit d
  refine ⟨c, fun ε hε ↦ squeeze_zero'
    (Eventually.of_forall fun n ↦ ratioDeviationProb_nonneg n d c ε) ?_
    (tendsto_const_div_atTop_nhds_zero_nat
      (((2 * (1 + 2 * (d * (d + 1))) ^ (4 * (d * (d + 1))) : ℕ) : ℝ) * (16 * d / ε ^ 2)))⟩
  filter_upwards [hc (ε / 2) (half_pos hε), eventually_ge_atTop (16 * (d + 1))] with n h1 h2
  exact ratioDeviationProb_le hd h2 hε h1

end MathlibExt.Combinatorics.RandomRegularIndependenceRatioAMR11Problem0018Wanted
