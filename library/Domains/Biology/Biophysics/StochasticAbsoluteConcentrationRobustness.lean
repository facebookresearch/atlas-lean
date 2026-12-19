/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Logic.Relation
import Domains.Biology.Dynamics.DeficiencyZero.RankIdentities
import Domains.Biology.Dynamics.DeficiencyZero.Existence
import Mathlib.Order.Preorder.Finite

/-!
# Stochastic absolute concentration robustness: non-terminal complexes are turned off

Terminality and recurrence describe return paths of complexes and population states.
Conservation means that a strictly positive real weight vector is orthogonal to every
reaction vector. A complex is turned off when some species has insufficient population.
The extinction theorem assumes conservation, deficiency one, a positive mass-action
equilibrium for positive rate constants, and two distinct ordered non-terminal complexes.
The graph balance lemma and the deficiency rank identity restrict the support of kernel
vectors. Applying the deficiency-zero existence theorem to an auxiliary network of unit
complexes supplies positive balancing weights for a finite reduced class of population
states. Conservation gives finiteness, domination disables the removed source, and
recurrence brings the original state into that class.

Sources: D. F. Anderson, G. A. Enciso, M. D. Johnston, "Stochastic analysis of biochemical
reaction networks with absolute concentration robustness", J. R. Soc. Interface 11 (2014)
20130943 (arXiv:1310.3761v2: Section 3 (definitions), and Section 3.1, Theorem 2).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.StochasticAbsoluteConcentrationRobustnessWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced

variable {S ρ : Type*} (N : ReactionNetwork S ρ)

/-- The complex `y` is terminal: every complex reachable from `y` by a directed path of reactions
reaches `y` back. -/
def IsTerminal (y : S → ℕ) : Prop :=
  ∀ y', Relation.ReflTransGen N.Reacts y y' → Relation.ReflTransGen N.Reacts y' y

/-- The complex `y` is non-terminal: it is a complex of the network and is not terminal. -/
def IsNonTerminal (y : S → ℕ) : Prop :=
  y ∈ N.complexes ∧ ¬ IsTerminal N y

/-- The network is conservative: some `w` with all entries positive is orthogonal to every
reaction vector. -/
def IsConservative [Fintype S] : Prop :=
  ∃ w : S → ℝ, (∀ s, 0 < w s) ∧ ∀ r, ∑ s, w s * ((N.prod r s : ℝ) - N.src r s) = 0

/-- The complex `y` is turned off at the state `x`: `x s < y s` for some species `s`. -/
def IsTurnedOff (y x : S → ℕ) : Prop :=
  ∃ s, x s < y s

/-- One step of the stochastic chain under stoichiometrically admissible kinetics: some reaction
`r` with `src r ≤ x` fires and moves `x` to `x - src r + prod r`. -/
def Step (x x' : S → ℕ) : Prop :=
  ∃ r, N.src r ≤ x ∧ x' = x - N.src r + N.prod r

/-- `x` is recurrent: every state reachable from `x` reaches `x` back. For a conservative network
this is positive recurrence under any stoichiometrically admissible kinetics. -/
def IsRecurrent (x : S → ℕ) : Prop :=
  ∀ x', Relation.ReflTransGen (Step N) x x' → Relation.ReflTransGen (Step N) x' x

private theorem abs_balanced {K R : Type*} [Finite K] [Fintype R] [DecidableEq K]
    (s t : R → K) (k : R → ℝ) (hk : ∀ r, 0 ≤ k r) (v : K → ℝ)
    (hbal : ∀ a, (∑ r, if s r = a then k r * v (s r) else 0) =
      ∑ r, if t r = a then k r * v (s r) else 0) :
    ∀ a, (∑ r, if s r = a then k r * |v (s r)| else 0) =
      ∑ r, if t r = a then k r * |v (s r)| else 0 := by
  let := Fintype.ofFinite K
  let out : K → ℝ := fun a => ∑ r, if s r = a then k r * |v (s r)| else 0
  let inn : K → ℝ := fun a => ∑ r, if t r = a then k r * |v (s r)| else 0
  have hle (a : K) : out a ≤ inn a := by
    have hfactor (f : ℝ → ℝ) :
        (∑ r, if s r = a then k r * f (v (s r)) else 0) =
          (∑ r, if s r = a then k r else 0) * f (v a) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      split_ifs with hr
      · rw [hr]
      · simp
    have hnonneg : 0 ≤ ∑ r, if s r = a then k r else 0 :=
      Finset.sum_nonneg fun r _ => by split_ifs <;> simp [hk r]
    calc out a = |∑ r, if s r = a then k r * v (s r) else 0| := by
          change (∑ r, if s r = a then k r * |v (s r)| else 0) = _
          have hid := hfactor (fun z => z)
          rw [hfactor abs, hid, abs_mul, abs_of_nonneg hnonneg]
      _ = |∑ r, if t r = a then k r * v (s r) else 0| := congrArg abs (hbal a)
      _ ≤ ∑ r, |if t r = a then k r * v (s r) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = inn a := by
          apply Finset.sum_congr rfl
          intro r _
          split_ifs <;> simp [abs_mul, abs_of_nonneg (hk r)]
  have htotal : (∑ a, inn a) = ∑ a, out a := by
    simp only [inn, out]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp
  have hsum : ∑ a, (inn a - out a) = 0 := by
    rw [Finset.sum_sub_distrib, htotal, sub_self]
  intro a
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => sub_nonneg.mpr (hle a))).mp hsum a (Finset.mem_univ a))).symm

private theorem terminal_of_balanced_ne_zero {K R : Type*} [Finite K] [Fintype R]
    [DecidableEq K] (s t : R → K) (k : R → ℝ) (hk : ∀ r, 0 < k r) (v : K → ℝ)
    (hbal : ∀ a, (∑ r, if s r = a then k r * v (s r) else 0) =
      ∑ r, if t r = a then k r * v (s r) else 0)
    {a : K} (ha : v a ≠ 0) :
    ∀ b, Relation.ReflTransGen (fun a b => ∃ r, s r = a ∧ t r = b) a b →
      Relation.ReflTransGen (fun a b => ∃ r, s r = a ∧ t r = b) b a := by
  classical
  let := Fintype.ofFinite K
  let w : K → ℝ := fun a => |v a|
  have hw : ∀ a, 0 ≤ w a := fun a => abs_nonneg _
  have hb := abs_balanced s t k (fun r => (hk r).le) v hbal
  change ∀ a, (∑ r, if s r = a then k r * w (s r) else 0) =
    ∑ r, if t r = a then k r * w (s r) else 0 at hb
  have hcut (T : Finset K) (hclosed : ∀ r, s r ∈ T → t r ∈ T)
      (r : R) (hs : s r ∉ T) (ht : t r ∈ T) : w (s r) = 0 := by
    have hsum := congrArg (fun f : K → ℝ => ∑ a ∈ T, f a) (funext hb)
    have heq : ∑ r, ((if t r ∈ T then k r * w (s r) else 0) -
        (if s r ∈ T then k r * w (s r) else 0)) = 0 := by
      simp only [Finset.sum_sub_distrib]
      conv_lhs at hsum => rw [Finset.sum_comm]
      conv_rhs at hsum => rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq] at hsum
      exact sub_eq_zero.mpr hsum.symm
    have hn (r : R) : 0 ≤ (if t r ∈ T then k r * w (s r) else 0) -
        (if s r ∈ T then k r * w (s r) else 0) := by
      by_cases hs : s r ∈ T
      · simp [hs, hclosed r hs]
      · simp only [hs, ite_false, sub_zero]
        split_ifs
        · exact mul_nonneg (hk r).le (hw _)
        · exact le_rfl
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hn r)).mp heq r
      (Finset.mem_univ r)
    simpa [hs, ht, (hk r).ne'] using hz
  let Q : K → K → Prop := fun a b => ∃ r, s r = a ∧ t r = b
  have hback (r : R) (hr : w (s r) ≠ 0) : Relation.ReflTransGen Q (t r) (s r) := by
    by_contra hn
    let T := Finset.univ.filter (Relation.ReflTransGen Q (t r))
    apply hr
    apply hcut T
    · intro r' hsrc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hsrc).2.tail ⟨r', rfl, rfl⟩⟩
    · simpa [T] using hn
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hnext (r : R) (hr : w (s r) ≠ 0) : w (t r) ≠ 0 := by
    intro hz
    have h := hb (t r)
    have ho : (∑ r', if s r' = t r then k r' * w (s r') else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r' _
      split_ifs with he
      · rw [he, hz, mul_zero]
      · rfl
    rw [ho] at h
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ => by
      split_ifs <;> simp [mul_nonneg (hk r').le (hw _)])).mp h.symm r
      (Finset.mem_univ r)
    exact hr (by simpa [(hk r).ne'] using hterm)
  intro b hab
  have h : w b ≠ 0 ∧ Relation.ReflTransGen Q b a := by
    induction hab with
    | refl => exact ⟨abs_ne_zero.mpr ha, Relation.ReflTransGen.refl⟩
    | tail _ hedge ih =>
      obtain ⟨r, rfl, rfl⟩ := hedge
      exact ⟨hnext r ih.1, (hback r ih.1).trans ih.2⟩
  exact h.2

private noncomputable def complexFlux {S ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork S ρ) [DecidableEq N.complexes]
    (k : ρ → ℝ) (v : N.complexes → ℝ) : N.complexes → ℝ :=
  ∑ r, (k r * v ⟨N.src r, Or.inl ⟨r, rfl⟩⟩) •
    (Pi.single (⟨N.prod r, Or.inr ⟨r, rfl⟩⟩ : N.complexes) 1 -
      Pi.single (⟨N.src r, Or.inl ⟨r, rfl⟩⟩ : N.complexes) 1)

open scoped Classical in
private theorem complexFlux_eq_zero_iff {S ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork S ρ) [DecidableEq N.complexes]
    (k : ρ → ℝ) (v : N.complexes → ℝ) :
    complexFlux N k v = 0 ↔ ∀ a : N.complexes,
      (∑ r, if N.src r = a.val then k r * v ⟨N.src r, Or.inl ⟨r, rfl⟩⟩ else 0) =
        ∑ r, if N.prod r = a.val then k r * v ⟨N.src r, Or.inl ⟨r, rfl⟩⟩ else 0 := by
  classical
  have hcoord (a : N.complexes) : complexFlux N k v a =
      (∑ r, if N.prod r = a.val then k r * v ⟨N.src r, Or.inl ⟨r, rfl⟩⟩ else 0) -
        ∑ r, if N.src r = a.val then k r * v ⟨N.src r, Or.inl ⟨r, rfl⟩⟩ else 0 := by
    simp [complexFlux, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply,
      smul_eq_mul, mul_sub, mul_ite, Finset.sum_sub_distrib, Subtype.ext_iff, eq_comm]
  constructor
  · intro h a
    have ha := congrFun h a
    rw [hcoord, Pi.zero_apply, sub_eq_zero] at ha
    exact ha.symm
  · intro h
    funext a
    rw [hcoord, Pi.zero_apply, sub_eq_zero]
    exact (h a).symm

/-- Let `p` be preserved by `R`-steps, and let every `R`-step between points satisfying `p` be a
`Q`-step of the subtype. Then an `R`-path from a point `x` satisfying `p` ends at a point
satisfying `p`, and lifts to a `Q`-path in the subtype. -/
private theorem reflTransGen_subtype_lift {α : Type*} {R : α → α → Prop} {p : α → Prop}
    {Q : Subtype p → Subtype p → Prop} (hclosed : ∀ a b, R a b → p a → p b)
    (hstep : ∀ a b, R a b → ∀ ha hb, Q ⟨a, ha⟩ ⟨b, hb⟩)
    {x z : α} (h : Relation.ReflTransGen R x z) (hx : p x) :
    ∃ hz : p z, Relation.ReflTransGen Q ⟨x, hx⟩ ⟨z, hz⟩ := by
  induction h with
  | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
  | tail _ hedge ih => exact ⟨hclosed _ _ hedge ih.1, ih.2.tail (hstep _ _ hedge _ _)⟩

private theorem complexFlux_ne_zero_of_nonterminal {S ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork S ρ) [DecidableEq N.complexes]
    (k : ρ → ℝ) (hk : ∀ r, 0 < k r)
    (v : N.complexes → ℝ) {y : S → ℕ} (hy : IsNonTerminal N y)
    (hv : v ⟨y, hy.1⟩ ≠ 0) : complexFlux N k v ≠ 0 := by
  classical
  intro hz
  apply hy.2
  let s : ρ → N.complexes := fun r => ⟨N.src r, Or.inl ⟨r, rfl⟩⟩
  let t : ρ → N.complexes := fun r => ⟨N.prod r, Or.inr ⟨r, rfl⟩⟩
  have hb : ∀ a, (∑ r, if s r = a then k r * v (s r) else 0) =
      ∑ r, if t r = a then k r * v (s r) else 0 := by
    simpa [s, t, Subtype.ext_iff] using (complexFlux_eq_zero_iff N k v).mp hz
  have hterm := terminal_of_balanced_ne_zero s t k hk v hb hv
  intro y' hpath
  obtain ⟨_, hcast⟩ := reflTransGen_subtype_lift
    (Q := fun a b => ∃ r, s r = a ∧ t r = b)
    (by rintro _ _ ⟨r, _, rfl⟩ _; exact Or.inr ⟨r, rfl⟩)
    (by rintro _ _ ⟨r, rfl, rfl⟩ _ _; exact ⟨r, rfl, rfl⟩) hpath hy.1
  exact (hterm _ hcast).lift Subtype.val (by
    rintro a b ⟨r, hr, ht⟩
    exact ⟨r, congrArg Subtype.val hr, congrArg Subtype.val ht⟩)

private theorem kernel_support {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (hδ : N.deficiency = 1)
    (k : ρ → ℝ) (hk : ∀ r, 0 < k r) (c : S → ℝ) (hc : ∀ s, 0 < c s)
    (heq : N.massActionField k c = 0) (v : N.complexes → ℝ)
    (hv : ∑ r, (k r * v ⟨N.src r, Or.inl ⟨r, rfl⟩⟩) •
      (fun s => (N.prod r s : ℝ) - N.src r s) = 0)
    {y₁ : S → ℕ} (hy₁ : IsNonTerminal N y₁) (hv₁ : v ⟨y₁, hy₁.1⟩ = 0)
    {y : S → ℕ} (hy : IsNonTerminal N y) : v ⟨y, hy.1⟩ = 0 := by
  classical
  let := Fintype.ofFinite N.complexes
  let s : ρ → N.complexes := fun r => ⟨N.src r, Or.inl ⟨r, rfl⟩⟩
  let t : ρ → N.complexes := fun r => ⟨N.prod r, Or.inr ⟨r, rfl⟩⟩
  let Y : (N.complexes → ℝ) →ₗ[ℝ] (S → ℝ) :=
    (Matrix.of fun i (a : N.complexes) => (a.val i : ℝ)).mulVecLin
  let Δ := Submodule.span ℝ (Set.range fun r =>
    (Pi.single (t r) 1 - Pi.single (s r) 1 : N.complexes → ℝ))
  let P := LinearMap.ker Y ⊓ Δ
  have hdim : Module.finrank ℝ P = 1 := by
    have h := N.card_sub_card_sub_finrank_eq_finrank_ker_inf Subtype.val s t
      (fun _ => rfl) (fun _ => rfl) N.linkageGraph (by
        intro a b
        simp only [ReactionNetwork.linkageGraph, SimpleGraph.fromRel_adj,
          ReactionNetwork.Reacts, s, t, Subtype.ext_iff, ← exists_or])
    rw [← Nat.card_eq_fintype_card] at h
    change N.deficiency = (Module.finrank ℝ P : ℤ) at h
    rw [hδ] at h
    exact_mod_cast h.symm
  have hmap (f : N.complexes → ℝ) : Y (complexFlux N k f) =
      ∑ r, (k r * f (s r)) • (fun i => (N.prod r i : ℝ) - N.src r i) := by
    simp only [complexFlux, map_sum, map_smul, map_sub]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    funext i
    simp [Y]
  have hmem (f : N.complexes → ℝ) (hf : Y (complexFlux N k f) = 0) :
      complexFlux N k f ∈ P := by
    refine ⟨hf, ?_⟩
    apply Submodule.sum_mem
    intro r _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨r, by simp [s, t]⟩
  let ψ : N.complexes → ℝ := fun a => ∏ i, c i ^ a.val i
  have hψ : ∀ a, 0 < ψ a := fun a => Finset.prod_pos fun i _ => pow_pos (hc i) _
  have hψmap : Y (complexFlux N k ψ) = 0 := by
    rw [hmap]
    funext i
    simpa [ReactionNetwork.massActionField, ψ, s, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using congrFun heq i
  have hψne := complexFlux_ne_zero_of_nonterminal N k hk ψ hy₁ (hψ _).ne'
  let pψ : P := ⟨complexFlux N k ψ, hmem ψ hψmap⟩
  let pv : P := ⟨complexFlux N k v, hmem v (by simpa [hmap, s] using hv)⟩
  have hpψ : pψ ≠ 0 := by
    intro hz
    apply hψne
    simpa [pψ] using congrArg Subtype.val hz
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hdim hpψ pv
  have hflux : complexFlux N k (fun z => v z - a * ψ z) = 0 := by
    have h := congrArg Subtype.val ha
    change a • complexFlux N k ψ = complexFlux N k v at h
    have he : complexFlux N k (fun z => v z - a * ψ z) =
        complexFlux N k v - a • complexFlux N k ψ := by
      simp only [complexFlux, mul_sub, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      rw [← mul_smul]
      congr 1
      ring
    rw [he]
    exact sub_eq_zero.mpr h.symm
  have hz₁ : v ⟨y₁, hy₁.1⟩ - a * ψ ⟨y₁, hy₁.1⟩ = 0 := by
    by_contra hn
    exact complexFlux_ne_zero_of_nonterminal N k hk _ hy₁ hn hflux
  have ha0 : a = 0 := by
    rw [hv₁, zero_sub, neg_eq_zero, mul_eq_zero] at hz₁
    exact hz₁.resolve_right (hψ _).ne'
  by_contra hn
  apply complexFlux_ne_zero_of_nonterminal N k hk v hy hn
  simpa [ha0] using hflux

private theorem weight_preserved {S ρ : Type*} [Fintype S] (N : ReactionNetwork S ρ)
    (w : S → ℝ) (hw : ∀ r, ∑ s, w s * ((N.prod r s : ℝ) - N.src r s) = 0)
    {x z : S → ℕ} (h : Step N x z) :
    (∑ s, w s * (z s : ℝ)) = ∑ s, w s * (x s : ℝ) := by
  obtain ⟨r, hr, rfl⟩ := h
  have he : (∑ s, w s * ((x - N.src r + N.prod r) s : ℝ)) =
      (∑ s, w s * (x s : ℝ)) + ∑ s, w s * ((N.prod r s : ℝ) - N.src r s) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Pi.add_apply, Pi.sub_apply, Nat.cast_add, Nat.cast_sub (hr s)]
    ring
  rw [he, hw r, add_zero]

private theorem finite_reachable {S ρ : Type*} [Fintype S] (N : ReactionNetwork S ρ)
    (hcons : IsConservative N) (x : S → ℕ) :
    {z | Relation.ReflTransGen (Step N) x z}.Finite := by
  classical
  obtain ⟨w, hw, hwr⟩ := hcons
  let W : ℝ := ∑ s, w s * (x s : ℝ)
  choose B hB using fun s => exists_nat_gt (W / w s)
  have hf : {z : S → ℕ | ∀ s, z s ∈ Set.Iic (B s)}.Finite :=
    Set.Finite.pi' fun s => Set.finite_Iic (B s)
  apply hf.subset
  intro z hz s
  have he : (∑ s, w s * (z s : ℝ)) = W := by
    induction hz with
    | refl => rfl
    | tail _ hedge ih => exact (weight_preserved N w hwr hedge).trans ih
  have hbound : w s * (z s : ℝ) ≤ W := by
    rw [← he]
    exact Finset.single_le_sum (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
      (Finset.mem_univ s)
  have hdiv : (z s : ℝ) ≤ W / w s := by
    apply (le_div_iff₀ (hw s)).mpr
    simpa [mul_comm] using hbound
  exact_mod_cast hdiv.trans (hB s).le

private def StepExcept {S ρ : Type*} (N : ReactionNetwork S ρ) (a x z : S → ℕ) : Prop :=
  ∃ r, N.src r ≠ a ∧ N.src r ≤ x ∧ z = x - N.src r + N.prod r

private theorem recurrent_exists {A : Type*} (R : A → A → Prop) (x : A)
    (hf : {z | Relation.ReflTransGen R x z}.Finite) :
    ∃ z, Relation.ReflTransGen R x z ∧
      ∀ z', Relation.ReflTransGen R z z' → Relation.ReflTransGen R z' z := by
  let : LE A := ⟨Relation.ReflTransGen R⟩
  let : IsTrans A (· ≤ ·) := ⟨fun _ _ _ => Relation.ReflTransGen.trans⟩
  obtain ⟨z, hz, hmax⟩ := hf.exists_maximal ⟨x, Relation.ReflTransGen.refl⟩
  exact ⟨z, hz, fun z' hz' => hmax (hz.trans hz') hz'⟩

private theorem sum_pairing {K R : Type*} [Fintype K] [Fintype R] [DecidableEq K]
    (s t : R → K) (α : R → ℝ) (f : K → ℝ) :
    (∑ r, α r * (f (t r) - f (s r))) =
      ∑ z, f z * ∑ r, α r * ((if t r = z then 1 else 0) -
        (if s r = z then 1 else 0)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp [mul_comm]

private theorem class_weights {S ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork S ρ) (a : S → ℕ) (ha : a ∈ N.complexes)
    (k : ρ → ℝ) (hk : ∀ r, 0 < k r) (z₀ : S → ℕ)
    (hf : {z | Relation.ReflTransGen (StepExcept N a) z₀ z}.Finite)
    (hz₀ : ∀ z, Relation.ReflTransGen (StepExcept N a) z₀ z →
      Relation.ReflTransGen (StepExcept N a) z z₀) :
    ∃ φ : N.complexes → ℝ, φ ⟨a, ha⟩ = 0 ∧
      (∀ (y : N.complexes) (z : S → ℕ), y.val ≠ a →
        Relation.ReflTransGen (StepExcept N a) z₀ z → y.val ≤ z → 0 < φ y) ∧
      ∑ r, (k r * φ ⟨N.src r, Or.inl ⟨r, rfl⟩⟩) •
        (fun s => (N.prod r s : ℝ) - N.src r s) = 0 := by
  classical
  let C : Set (S → ℕ) := {z | Relation.ReflTransGen (StepExcept N a) z₀ z}
  have : Finite C := hf.to_subtype
  let := Fintype.ofFinite C
  let E := {zr : C × ρ // N.src zr.2 ≠ a ∧ N.src zr.2 ≤ zr.1.val}
  let s : E → C := fun e => e.val.1
  let t : E → C := fun e => ⟨e.val.1.val - N.src e.val.2 + N.prod e.val.2,
    e.val.1.property.tail ⟨e.val.2, e.property.1, e.property.2, rfl⟩⟩
  let M : ReactionNetwork C E := ⟨fun e => Pi.single (s e) 1, fun e => Pi.single (t e) 1⟩
  have hδ : ∀ α : E → ℝ,
      ∑ e, α e • (fun z => (M.prod e z : ℝ) - M.src e z) = 0 →
      ∀ η : (C → ℕ) → ℝ, ∑ e, α e * (η (M.prod e) - η (M.src e)) = 0 := by
    intro α hα η
    have hcoord (z : C) : ∑ e, α e * ((if t e = z then 1 else 0) -
        (if s e = z then 1 else 0)) = 0 := by
      simpa [M, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eq_comm]
        using congrFun hα z
    rw [sum_pairing s t α (fun z => η (Pi.single z 1))]
    simp only [hcoord, mul_zero, Finset.sum_const_zero]
  have hlift (u v : C) (hpath : Relation.ReflTransGen (StepExcept N a) u.val v.val) :
      Relation.ReflTransGen (fun u v : C => StepExcept N a u.val v.val) u v := by
    exact (reflTransGen_subtype_lift (Q := fun u v : C => StepExcept N a u.val v.val)
      (fun _ _ hedge hmem => Relation.ReflTransGen.tail hmem hedge)
      (fun _ _ hedge _ _ => hedge) hpath u.property).2
  have hwr (e : E) : Relation.ReflTransGen M.Reacts (M.prod e) (M.src e) := by
    apply Relation.ReflTransGen.lift (fun z : C => Pi.single z 1) ?_ _ _
      (hlift (t e) (s e) ((hz₀ _ (t e).property).trans (s e).property))
    rintro u v ⟨r, hr, hen, he⟩
    refine ⟨⟨(u, r), hr, hen⟩, rfl, ?_⟩
    change Pi.single (t (⟨(u, r), hr, hen⟩ : E)) 1 = Pi.single v 1
    apply congrArg (fun z : C => Pi.single z (1 : ℕ))
    exact Subtype.ext he.symm
  obtain ⟨v, hv, hcb⟩ := M.exists_pos_isComplexBalanced_of_deficiency_zero hδ hwr
    (fun e => hk e.val.2)
  have hmass := M.massActionField_eq_zero_of_isComplexBalanced hcb
  have hprod (e : E) : (∏ z, v z ^ M.src e z) = v (s e) := by
    simp [M, Pi.single_apply]
  have hcoord (z : C) : ∑ e, (k e.val.2 * v (s e)) *
      ((if t e = z then 1 else 0) - (if s e = z then 1 else 0)) = 0 := by
    simpa [ReactionNetwork.massActionField, hprod, M, Pi.single_apply, eq_comm]
      using congrFun hmass z
  have hflow (i : S) : ∑ e, (k e.val.2 * v (s e)) *
      ((N.prod e.val.2 i : ℝ) - N.src e.val.2 i) = 0 := by
    have h := sum_pairing s t (fun e => k e.val.2 * v (s e)) (fun z => (z.val i : ℝ))
    have hdisp (e : E) : (t e).val i - (s e).val i =
        (N.prod e.val.2 i : ℝ) - N.src e.val.2 i := by
      simp only [t, s, Pi.add_apply, Pi.sub_apply, Nat.cast_add,
        Nat.cast_sub (e.property.2 i)]
      ring
    simp only [hdisp, hcoord, mul_zero, Finset.sum_const_zero] at h
    exact h
  let φ : N.complexes → ℝ := fun y => ∑ z : C, if y.val ≠ a ∧ y.val ≤ z.val then v z else 0
  refine ⟨φ, ?_, ?_, ?_⟩
  · simp [φ]
  · intro y z hy hz hen
    have hterm := Finset.single_le_sum (s := Finset.univ)
      (f := fun z : C => if y.val ≠ a ∧ y.val ≤ z.val then v z else 0)
      (fun z _ => by split_ifs <;> simp [(hv z).le]) (Finset.mem_univ (⟨z, hz⟩ : C))
    exact (hv ⟨z, hz⟩).trans_le (by simpa [φ, hy, hen] using hterm)
  · funext i
    let F : C × ρ → ℝ := fun zr => k zr.2 * v zr.1 *
      ((N.prod zr.2 i : ℝ) - N.src zr.2 i)
    have he : (∑ e : E, F e.val) = ∑ zr : C × ρ,
        if N.src zr.2 ≠ a ∧ N.src zr.2 ≤ zr.1.val then F zr else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter
        (fun zr : C × ρ => N.src zr.2 ≠ a ∧ N.src zr.2 ≤ zr.1.val)) (by simp) F,
        Finset.sum_filter]
    have hsum : (∑ r, k r * φ ⟨N.src r, Or.inl ⟨r, rfl⟩⟩ *
        ((N.prod r i : ℝ) - N.src r i)) = ∑ e : E, F e.val := by
      rw [he, Fintype.sum_prod_type]
      simp only [φ, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> simp [F]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hsum, F, s]
      using hflow i

/-- **Non-terminal complexes are turned off at positive recurrent states** (Anderson–Enciso–
Johnston 2014, Theorem 2). Let `N` have finitely many species and reactions, be conservative
(some `w` with positive entries is orthogonal to every reaction vector), have deficiency one,
and have a positive equilibrium of the deterministic mass-action system for some positive rate
constants `k` (some `c` with all entries positive has `massActionField k c = 0`). Suppose there
are two distinct non-terminal complexes `y₁` and `y₂` with `y₁ ≪ y₂`, that is `y₂ ≤ y₁`
componentwise. Then every non-terminal complex is turned off at every positive recurrent state
`x` of the stochastic model with stoichiometrically admissible kinetics.

Source: D. F. Anderson, G. A. Enciso, M. D. Johnston, J. R. Soc. Interface 11 (2014) 20130943,
Theorem 2. -/
public theorem isTurnedOff_of_isRecurrent [Fintype S] [Fintype ρ] (hcons : IsConservative N)
    (hδ : N.deficiency = 1)
    (heq : ∃ k : ρ → ℝ, (∀ r, 0 < k r) ∧ ∃ c : S → ℝ, (∀ s, 0 < c s) ∧ N.massActionField k c = 0)
    {y₁ y₂ : S → ℕ} (hy₁ : IsNonTerminal N y₁) (hy₂ : IsNonTerminal N y₂) (hne : y₁ ≠ y₂)
    (hdom : y₂ ≤ y₁) {x : S → ℕ} (hx : IsRecurrent N x) {y : S → ℕ} (hy : IsNonTerminal N y) :
    IsTurnedOff y x := by
  classical
  obtain ⟨k, hk, c, hc, heqc⟩ := heq
  have hmono : StepExcept N y₁ ≤ Step N := by
    rintro u v ⟨r, _, hen, he⟩
    exact ⟨r, hen, he⟩
  have hf : {z | Relation.ReflTransGen (StepExcept N y₁) x z}.Finite :=
    (finite_reachable N hcons x).subset
    (fun z hz => Relation.ReflTransGen.mono hmono _ _ hz)
  obtain ⟨z₀, hxz₀, hz₀⟩ := recurrent_exists (StepExcept N y₁) x hf
  have hf₀ : {z | Relation.ReflTransGen (StepExcept N y₁) z₀ z}.Finite :=
    hf.subset fun z hz => hxz₀.trans hz
  obtain ⟨φ, hφ₁, hφpos, hφnet⟩ := class_weights N y₁ hy₁.1 k hk z₀ hf₀ hz₀
  have hφzero {y : S → ℕ} (hy : IsNonTerminal N y) : φ ⟨y, hy.1⟩ = 0 :=
    kernel_support N hδ k hk c hc heqc φ hφnet hy₁ hφ₁ hy
  have hoff₂ (z : S → ℕ) (hz : Relation.ReflTransGen (StepExcept N y₁) z₀ z) :
      IsTurnedOff y₂ z := by
    by_contra hn
    have hen : y₂ ≤ z := by
      change ∀ i, y₂ i ≤ z i
      simpa only [IsTurnedOff, not_exists, not_lt] using hn
    exact (hφpos ⟨y₂, hy₂.1⟩ z hne.symm hz hen).ne' (hφzero hy₂)
  have hoff₁ (z : S → ℕ) (hz : Relation.ReflTransGen (StepExcept N y₁) z₀ z) :
      IsTurnedOff y₁ z := by
    obtain ⟨i, hi⟩ := hoff₂ z hz
    exact ⟨i, hi.trans_le (hdom i)⟩
  have hclosed {u v : S → ℕ} (hu : Relation.ReflTransGen (StepExcept N y₁) z₀ u)
      (hstep : Step N u v) : Relation.ReflTransGen (StepExcept N y₁) z₀ v := by
    obtain ⟨r, hen, he⟩ := hstep
    have hsrc : N.src r ≠ y₁ := by
      intro hr
      obtain ⟨i, hi⟩ := hoff₁ u hu
      rw [hr] at hen
      exact (Nat.not_lt_of_ge (hen i)) hi
    exact hu.tail ⟨r, hsrc, hen, he⟩
  have hback := hx z₀ (Relation.ReflTransGen.mono hmono _ _ hxz₀)
  have hreach (z : S → ℕ) (hz : Relation.ReflTransGen (Step N) z₀ z) :
      Relation.ReflTransGen (StepExcept N y₁) z₀ z := by
    induction hz with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hedge ih => exact hclosed ih hedge
  have hclass := hreach x hback
  by_cases he : y = y₁
  · simpa only [he] using hoff₁ x hclass
  · by_contra hn
    have hen : y ≤ x := by
      change ∀ i, y i ≤ x i
      simpa only [IsTurnedOff, not_exists, not_lt] using hn
    exact (hφpos ⟨y, hy.1⟩ x he hclass hen).ne' (hφzero hy)

end WantedExt.Biology.Biophysics.StochasticAbsoluteConcentrationRobustnessWanted
