/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Constraint sampling for convex programs

A convex program in a real vector space of finite dimension `d`, with a huge or infinite family of
convex constraints `x ∈ C δ` indexed by a probability space, is replaced by the program with `N`
independently drawn constraints. If the sampled programs have unique minimizers, the programs with
`N + 1` constraints attain their minimum and the event that the minimizer violates a new constraint
is measurable, then the minimizer violates in expectation at most a fraction `d / (N + 1)` of the
constraints (`integral_measureReal_violation_le`). The deterministic step is that a convex program
has at most `d` support constraints, constraints whose removal allows a strictly better point
(`ncard_support_le_finrank`), by Helly's theorem (`Convex.helly_theorem'`).

## References

* [G. Calafiore and M. C. Campi, *Uncertain convex programs: randomized solutions and confidence
  levels*, Mathematical Programming 102(1), 25–46, 2005][calafiore2005uncertain] (read:
  Definitions 1 and 3, Theorem 1, Corollary 1, Definition 4, Theorem 2 and Section 3.2).
* [G. C. Calafiore and M. C. Campi, *The scenario approach to robust control design*, IEEE
  Transactions on Automatic Control 51(5), 742–753, 2006][calafiore2006scenario] (read:
  Assumption 2, Lemma 1, Definition 4 and Theorem 3 with its proof).
-/

@[expose] public section

open MeasureTheory Finset Module

namespace MathlibExt.Analysis.Convex.ConstraintSampling

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **At most $d$ support constraints of a convex program in dimension $d$.** Let $E$ be a real
vector space of finite dimension $d$, $X \subseteq E$ a convex set, $C_1, \dots, C_m \subseteq E$
convex sets, and $\ell : E \to \mathbb R$ a function whose strict sublevel sets $\{x : \ell(x) <
t\}$ are convex (for example a linear or a convex function). Let $x^*$ minimize $\ell$ over $X \cap
C_1 \cap \dots \cap C_m$. Call $C_i$ a support constraint if removing it allows a strictly better
point: some $z$ in $X \cap \bigcap_{j \ne i} C_j$ has $\ell(z) < \ell(x^*)$. Then at most $d$ of the
constraints are support constraints. In particular, if for each $i$ the program without $C_i$ has a
unique minimizer $y_i$, then $y_i \ne x^*$ for at most $d$ indices $i$.

Source: Theorem 2 of [G. Calafiore and M. C. Campi, *Uncertain convex programs: randomized
solutions and confidence levels*, Mathematical Programming 102(1), 25–46,
2005][calafiore2005uncertain] (read), for any minimizer $x^*$ of the full program, in
$\mathbb R^d$, for a linear objective and closed convex constraint sets, a support constraint
being one whose removal leaves a program with a minimizer of strictly smaller value; and Theorem 3
of [G. C. Calafiore and M. C. Campi, *The scenario approach to robust control design*, IEEE
Transactions on Automatic Control 51(5), 742–753, 2006][calafiore2006scenario] (read), for unique
minimizers of the full program and of each program with one constraint removed, proved there by
Helly's theorem in a hyperplane. Derived here: any objective with convex strict sublevel sets,
constraint sets that need not be closed, and a strictly better point instead of a minimizer of the
program with one constraint removed, by Helly's theorem for the constraint sets and the set
$\{\ell < \ell(x^*)\}$. -/
theorem ncard_support_le_finrank [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {X : Set E}
    (hX : Convex ℝ X) {C : ι → Set E} (hC : ∀ i, Convex ℝ (C i)) {ℓ : E → ℝ}
    (hℓ : ∀ t, Convex ℝ {x | ℓ x < t}) {x : E} (hx : x ∈ X ∩ ⋂ i, C i)
    (hxmin : ∀ z ∈ X ∩ ⋂ i, C i, ℓ x ≤ ℓ z) :
    {i | ∃ z ∈ X ∩ ⋂ j, ⋂ (_ : j ≠ i), C j, ℓ z < ℓ x}.ncard ≤ finrank ℝ E := by
  classical
  have := Fintype.ofFinite ι
  set I : Finset ι := {i | ∃ z ∈ X ∩ ⋂ j, ⋂ (_ : j ≠ i), C j, ℓ z < ℓ x}
  rw [show {i | ∃ z ∈ X ∩ ⋂ j, ⋂ (_ : j ≠ i), C j, ℓ z < ℓ x} = (I : Set ι) by ext; simp [I],
    Set.ncard_coe_finset]
  -- a strictly better point for each support constraint
  set y : ι → E := fun i =>
    if h : ∃ z ∈ X ∩ ⋂ j, ⋂ (_ : j ≠ i), C j, ℓ z < ℓ x then h.choose else x
  have hyI : ∀ i ∈ I, y i ∈ X ∩ ⋂ j, ⋂ (_ : j ≠ i), C j ∧ ℓ (y i) < ℓ x := fun i hi => by
    have h : ∃ z ∈ X ∩ ⋂ j, ⋂ (_ : j ≠ i), C j, ℓ z < ℓ x := (mem_filter.1 hi).2
    simp only [y, h, ↓reduceDIte]
    exact h.choose_spec
  have hlt : ∀ i ∈ I, ℓ (y i) < ℓ x := fun i hi => (hyI i hi).2
  by_contra hcon
  push Not at hcon
  -- the half-space and the constraint sets restricted to the constraints outside `I`
  set F : Option ι → Set E := fun o => match o with
    | none => {z | ℓ z < ℓ x}
    | some i => X ∩ C i ∩ ⋂ k, ⋂ (_ : k ∉ I), C k
  have hFc : ∀ o ∈ I.insertNone, Convex ℝ (F o) := fun o _ => by
    cases o with
    | none => exact hℓ _
    | some i => exact (hX.inter (hC i)).inter (convex_iInter fun k => convex_iInter fun _ => hC k)
  have hxF : ∀ i, x ∈ F (some i) := fun i => by
    have h := Set.mem_iInter.1 hx.2
    exact ⟨⟨hx.1, h i⟩, Set.mem_iInter₂.2 fun k _ => h k⟩
  have hyF : ∀ i ∈ I, ∀ j ≠ i, y i ∈ F (some j) := fun i hi j hj => by
    have h := (hyI i hi).1
    simp only [Set.mem_inter_iff, Set.mem_iInter] at h
    refine ⟨⟨h.1, h.2 j hj⟩, Set.mem_iInter₂.2 fun k hk => h.2 k ?_⟩
    rintro rfl
    exact hk hi
  obtain ⟨z, hz⟩ := Convex.helly_theorem' (s := I.insertNone) (F := F) hFc fun J hJ hJcard => by
    by_cases hnone : none ∈ J
    · -- some constraint of `I` is left out, and its better point is a common point
      obtain ⟨i, hi, hiJ⟩ : ∃ i ∈ I, some i ∉ J := by
        by_contra h
        push Not at h
        have hsub : I.insertNone ⊆ J := fun o ho => by
          cases o with
          | none => exact hnone
          | some i => exact h i (by simpa using ho)
        have := card_le_card hsub
        rw [card_insertNone] at this
        omega
      refine ⟨y i, Set.mem_iInter₂.2 fun o ho => ?_⟩
      cases o with
      | none => exact hlt i hi
      | some j =>
          refine hyF i hi j ?_
          rintro rfl
          exact hiJ ho
    · refine ⟨x, Set.mem_iInter₂.2 fun o ho => ?_⟩
      cases o with
      | none => exact absurd ho hnone
      | some j => exact hxF j
  -- a common point is feasible and better than `x`
  have hz' := Set.mem_iInter₂.1 hz
  obtain ⟨i₀, hi₀⟩ : I.Nonempty := by
    rw [← card_pos]
    omega
  have hzX : z ∈ X := (hz' (some i₀) (by simp [hi₀])).1.1
  have hzC : ∀ k, z ∈ C k := fun k => by
    by_cases hk : k ∈ I
    · exact (hz' (some k) (by simp [hk])).1.2
    · exact Set.mem_iInter₂.1 (hz' (some i₀) (by simp [hi₀])).2 k hk
  have hzl : ℓ z < ℓ x := hz' none (by simp)
  have := hxmin z ⟨hzX, Set.mem_iInter.2 hzC⟩
  linarith

/-- **Constraint sampling for convex programs in dimension $d$: with unique minimizers of the
sampled programs, attained minima with $N + 1$ constraints and a measurable violation event, the
expected violation is at most $d / (N + 1)$.** Let $E$ be a real vector space of finite dimension
$d$, $X \subseteq E$ a convex set, $\ell : E \to \mathbb R$ a function with convex strict sublevel
sets (for example a linear function), and, for each $\delta$ in a probability space $(\Delta, \mu)$,
a convex set $C_\delta \subseteq E$. For $N$ constraints $\delta_1, \dots, \delta_N$ let
$x^*(\delta_1, \dots, \delta_N)$ be the unique minimizer of $\ell$ over $X \cap C_{\delta_1} \cap
\dots \cap C_{\delta_N}$, assumed to exist for every choice of the constraints, and assume that
$\ell$ attains its minimum over $X \cap C_{\delta_1} \cap \dots \cap C_{\delta_{N+1}}$ for every
choice of $N + 1$ constraints. Let $V(\delta_1, \dots, \delta_N) = \mu\{\delta : x^*(\delta_1,
\dots, \delta_N) \notin C_\delta\}$ be the probability that the minimizer violates a new constraint,
and assume that the set of $(\delta_1, \dots, \delta_N, \delta)$ with $x^*(\delta_1, \dots,
\delta_N) \notin C_\delta$ is measurable. If $\delta_1, \dots, \delta_N$ are independent with law
$\mu$, then $$E\bigl[V(\delta_1, \dots, \delta_N)\bigr] \le \frac{d}{N + 1},$$ and, for every
$\varepsilon > 0$, $V(\delta_1, \dots, \delta_N) \le \varepsilon$ with probability at least $1 - d /
(\varepsilon (N + 1))$.

Source: Theorem 1 and Corollary 1 of [G. Calafiore and M. C. Campi, *Uncertain convex programs:
randomized solutions and confidence levels*, Mathematical Programming 102(1), 25–46,
2005][calafiore2005uncertain] (read), in $\mathbb R^d$ for a linear objective, a closed convex set
$X$, constraints $f(x, \delta) \le 0$ with $f$ convex in $x$, and sampled programs with a unique
minimizer; their proof in Section 3.2 uses only a minimizer of the program with $N + 1$
constraints, and their Section 4.3 states the bound for a convex continuous objective. Derived
here: any objective with convex strict sublevel sets and constraint sets that need not be
closed. -/
theorem integral_measureReal_violation_le [FiniteDimensional ℝ E] {Δ : Type*}
    [MeasurableSpace Δ] {μ : Measure Δ} [IsProbabilityMeasure μ] {X : Set E} (hX : Convex ℝ X)
    {C : Δ → Set E} (hC : ∀ δ, Convex ℝ (C δ)) {ℓ : E → ℝ} (hℓ : ∀ t, Convex ℝ {x | ℓ x < t})
    {N : ℕ} (x : (Fin N → Δ) → E)
    (hx : ∀ T, x T ∈ X ∩ ⋂ i, C (T i) ∧ ∀ z ∈ X ∩ ⋂ i, C (T i), z ≠ x T → ℓ (x T) < ℓ z)
    (hex : ∀ S : Fin (N + 1) → Δ, ∃ z ∈ X ∩ ⋂ i, C (S i), ∀ w ∈ X ∩ ⋂ i, C (S i), ℓ z ≤ ℓ w)
    (hmeas : MeasurableSet {p : (Fin N → Δ) × Δ | x p.1 ∉ C p.2}) :
    ∫ T, μ.real {δ | x T ∉ C δ} ∂Measure.pi (fun _ => μ) ≤ finrank ℝ E / (N + 1) ∧
      ∀ ε > 0, 1 - finrank ℝ E / (ε * (N + 1)) ≤
        (Measure.pi fun _ => μ).real {T | μ.real {δ | x T ∉ C δ} ≤ ε} := by
  classical
  set d := finrank ℝ E
  set P := Measure.pi fun _ : Fin (N + 1) => μ
  set Q := Measure.pi fun _ : Fin N => μ
  set B := {p : (Fin N → Δ) × Δ | x p.1 ∉ C p.2}
  set B' : Set (Δ × (Fin N → Δ)) := {q | x q.2 ∉ C q.1}
  have hB' : MeasurableSet B' := measurable_swap hmeas
  set A : Fin (N + 1) → Set (Fin (N + 1) → Δ) := fun i => {S | x (i.removeNth S) ∉ C (S i)}
  have hA : ∀ i, A i = MeasurableEquiv.piFinSuccAbove (fun _ => Δ) i ⁻¹' B' := fun i => rfl
  have hAm : ∀ i, MeasurableSet (A i) := fun i => by
    rw [hA]; exact (MeasurableEquiv.measurable _) hB'
  -- the probability that the solution without constraint `i` violates constraint `i`
  set L := ∫⁻ T, μ {δ | x T ∉ C δ} ∂Q
  have hPA : ∀ i, P (A i) = L := fun i => by
    rw [hA, (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => μ) i).measure_preimage
      hB'.nullMeasurableSet, Measure.prod_apply_symm hB']
    rfl
  -- at most `d` of the solutions without one constraint violate it
  have hcount : ∀ S, (∑ i, (A i).indicator (1 : (Fin (N + 1) → Δ) → ENNReal) S) ≤ d := by
    intro S
    obtain ⟨z, hz, hzmin⟩ := hex S
    have hset : ∀ i, X ∩ ⋂ j, C (i.removeNth S j) = X ∩ ⋂ k, ⋂ (_ : k ≠ i), C (S k) := fun i => by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_iInter, Fin.removeNth]
      refine and_congr_right fun _ => ⟨fun h k hk => ?_, fun h j => h _ (Fin.succAbove_ne i j)⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      exact h j
    have h := ncard_support_le_finrank hX (fun k => hC (S k)) hℓ hz hzmin
    -- the solution without a violated constraint is strictly better than `z`
    have hsub : {i | S ∈ A i} ⊆
        {i | ∃ w ∈ X ∩ ⋂ j, ⋂ (_ : j ≠ i), C (S j), ℓ w < ℓ z} := fun i hi => by
      have hxi := hx (i.removeNth S)
      rw [hset i] at hxi
      refine ⟨x (i.removeNth S), hxi.1, hxi.2 z ⟨hz.1, ?_⟩ fun heq => hi ?_⟩
      · simp only [Set.mem_iInter]
        exact fun k _ => Set.mem_iInter.1 hz.2 k
      · rw [← heq]
        exact Set.mem_iInter.1 hz.2 i
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans h
    calc (∑ i, (A i).indicator (1 : (Fin (N + 1) → Δ) → ENNReal) S)
        = ((univ.filter fun i => S ∈ A i).card : ENNReal) := by
          simp only [Set.indicator_apply, Pi.one_apply]
          rw [sum_boole]
      _ ≤ d := by
          have e : {i | S ∈ A i}.ncard = (univ.filter fun i => S ∈ A i).card := by
            rw [← Set.ncard_coe_finset]
            congr 1
            ext i
            simp
          rw [e] at hle
          exact_mod_cast hle
  -- `(N + 1) L ≤ d`
  have hNL : (N + 1 : ENNReal) * L ≤ d := by
    calc (N + 1 : ENNReal) * L = ∑ i : Fin (N + 1), P (A i) := by
          simp [hPA, sum_const, card_univ, Fintype.card_fin]
      _ = ∫⁻ S, ∑ i, (A i).indicator 1 S ∂P := by
          rw [lintegral_finsetSum _ fun i _ => measurable_one.indicator (hAm i)]
          exact sum_congr rfl fun i _ => (lintegral_indicator_one (hAm i)).symm
      _ ≤ ∫⁻ _S, (d : ENNReal) ∂P := lintegral_mono hcount
      _ = d := by simp [P]
  -- the violation probability as a function of the sample
  set Vf : (Fin N → Δ) → ℝ := fun T => μ.real {δ | x T ∉ C δ}
  have hVm : Measurable Vf := (measurable_measure_prodMk_left hmeas).ennreal_toReal
  have hV01 : ∀ T, 0 ≤ Vf T ∧ Vf T ≤ 1 := fun T => ⟨measureReal_nonneg, measureReal_le_one⟩
  have hVint : Integrable Vf Q :=
    Integrable.of_bound hVm.aestronglyMeasurable 1 (ae_of_all _ fun T => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hV01 T).1]; exact (hV01 T).2)
  have hint : ∫ T, Vf T ∂Q = L.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun T => (hV01 T).1)
      hVm.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun T => ?_
    simp only [Vf, measureReal_def]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hLtop : L ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (by positivity)] at hNL
    exact ENNReal.natCast_ne_top d (top_le_iff.1 hNL)
  have hmain : ∫ T, Vf T ∂Q ≤ d / (N + 1) := by
    rw [hint, le_div_iff₀ (by positivity)]
    have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top d) hNL
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
    have e : (N + 1 : ENNReal).toReal = N + 1 := by norm_cast
    rw [e] at h
    linarith
  refine ⟨hmain, fun ε hε => ?_⟩
  -- Markov's inequality
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun T => (hV01 T).1) hVint ε
  have hgt : Q.real {T | ε < Vf T} ≤ d / (ε * (N + 1)) := by
    have h1 : Q.real {T | ε < Vf T} ≤ Q.real {T | ε ≤ Vf T} :=
      measureReal_mono fun T (hT : ε < Vf T) => show ε ≤ Vf T from le_of_lt hT
    rw [le_div_iff₀ (by positivity)]
    have h2 := hmk.trans hmain
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : Q.real {T | ε < Vf T} * (ε * (N + 1)) ≤ ε * Q.real {T | ε ≤ Vf T} * (N + 1) := by
      have : 0 ≤ ε * (N + 1) := by positivity
      nlinarith
    linarith
  have hcompl : Q.real {T | Vf T ≤ ε} = 1 - Q.real {T | ε < Vf T} := by
    rw [← probReal_compl_eq_one_sub (measurableSet_lt measurable_const hVm)]
    congr 1
    ext T
    simp
  change 1 - d / (ε * (N + 1)) ≤ Q.real {T | Vf T ≤ ε}
  rw [hcompl]
  linarith

end MathlibExt.Analysis.Convex.ConstraintSampling
