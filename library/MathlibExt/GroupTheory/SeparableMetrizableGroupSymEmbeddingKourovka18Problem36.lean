/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Algebra.Order.Group.End
import Mathlib.Analysis.Real.Cardinality

/-!
# A separable metrizable group with no embedding into the permutations of `ℕ`

Write `Sym(ℕ)` for the group of all permutations of `ℕ`. The claim
`separableMetrizableGroupEmbedsInSym` says that a metrizable, separable group topology on a group
forces the group to have an injective homomorphism to `Sym(ℕ)`. This module refutes it. The
counterexample is `ℝ ≃o ℝ`, the group of increasing homeomorphisms of the real line, with the
topology of pointwise convergence at the rational numbers.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Problem 18.36 (J. D. Dixon) (not read; unverified). UnsolvedMath
record UM-00701465 (`KOU-18.36`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SeparableMetrizableGroupSymEmbeddingKourovka18Problem36Wanted

/-- **Claim of Kourovka Problem 18.36.** The proposition, raised as a question by J. D. Dixon, that
whenever some topology on a group $G$ is metrizable and separable and makes multiplication and
inversion continuous, there is an injective group homomorphism $G \to \mathrm{Sym}(\mathbb{N})$,
where $\mathrm{Sym}(\mathbb{N})$ is the group of all permutations of the natural numbers. No
continuity is asked of the homomorphism. -/
def separableMetrizableGroupEmbedsInSym : Prop :=
  ∀ (G : Type) [Group G],
    (∃ t : TopologicalSpace G, @IsTopologicalGroup G t _ ∧
      @TopologicalSpace.MetrizableSpace G t ∧ @TopologicalSpace.SeparableSpace G t) →
    ∃ f : G →* Equiv.Perm ℕ, Function.Injective f

open scoped commutatorElement

/-! ### Actions of infinite powers on `ℕ` -/

/-- The elements of `G` that fix `y` when `G` acts on `ℕ` through `F`. -/
private abbrev fixer {G : Type*} [Group G] (F : G →* Equiv.Perm ℕ) (y : ℕ) : Subgroup G :=
  (MulAction.stabilizer (Equiv.Perm ℕ) y).comap F

/-- If `ℕ → K` acts on `ℕ`, some coordinate takes every value on the elements fixing `y`. -/
private lemma exists_coordinate {K : Type*} [Group K] (F : (ℕ → K) →* Equiv.Perm ℕ) (y : ℕ) :
    ∃ n, ∀ k, ∃ h ∈ fixer F y, h n = k := by
  by_contra! hcon
  choose z hz using hcon
  choose! g hg using fun (j : ℕ) (hj : ∃ g, F g y = j) ↦ hj
  let x : ℕ → K := fun n ↦ g n n * z n
  have hx := hg (F x y) ⟨x, rfl⟩
  refine hz (F x y) ((g (F x y))⁻¹ * x) ?_ (by simp [x])
  change F ((g (F x y))⁻¹ * x) y = y
  rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, hx]

/-- If `ℕ → K` acts on `ℕ`, then for some `i` every family that is a commutator at `i` and `1`
elsewhere fixes `y`. -/
private lemma exists_mulSingle {K : Type*} [Group K] (F : (ℕ → K) →* Equiv.Perm ℕ) (y : ℕ) :
    ∃ i, ∀ a b : K, Pi.mulSingle i ⁅a, b⁆ ∈ fixer F y := by
  let ρ : (ℕ → ℕ → K) →* (ℕ → K) :=
    { toFun u i := u i.unpair.1 i.unpair.2
      map_one' := rfl
      map_mul' _ _ := rfl }
  obtain ⟨n, hn⟩ := exists_coordinate (F.comp ρ) y
  obtain ⟨m, hm⟩ := exists_coordinate
    (F.comp (ρ.comp (MonoidHom.mulSingle (fun _ ↦ ℕ → K) n))) y
  refine ⟨Nat.pair n m, fun a b ↦ ?_⟩
  obtain ⟨u, hu, hun⟩ := hn (Pi.mulSingle m a)
  obtain ⟨v, hv, hvm⟩ := hm b
  have huv : ⁅ρ u, ρ (Pi.mulSingle n v)⁆ = Pi.mulSingle (Nat.pair n m) ⁅a, b⁆ := by
    ext i
    obtain ⟨p, q, rfl⟩ : ∃ p q, i = Nat.pair p q := ⟨_, _, i.pair_unpair.symm⟩
    rcases eq_or_ne p n with rfl | hp
    · rcases eq_or_ne q m with rfl | hq
      · simp [ρ, commutatorElement_def, hun, hvm]
      · simp [ρ, commutatorElement_def, hun, hq, Pi.mulSingle_apply, Nat.pair_eq_pair]
    · simp [ρ, commutatorElement_def, hp, Pi.mulSingle_apply, Nat.pair_eq_pair]
  rw [← huv, commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem hu hv) (inv_mem hu)) (inv_mem hv)

/-! ### Gluing order automorphisms along the fibres of a monotone map -/

/-- The order automorphisms that preserve every fibre of `c`. -/
private def fibrewise {α ι : Type*} [LinearOrder α] (c : α → ι) : Subgroup (α ≃o α) where
  carrier := {g | ∀ x, c (g x) = c x}
  one_mem' _ := rfl
  mul_mem' hf hg x := (hf _).trans (hg x)
  inv_mem' {g} hg x := by simpa using (hg (g⁻¹ x)).symm

/-- The order automorphism that acts on the fibre of `c` over `i` as `w i`. -/
private def glue {α ι : Type*} [LinearOrder α] [LinearOrder ι] {c : α → ι} (hc : Monotone c) :
    (ι → fibrewise c) →* (α ≃o α) where
  toFun w :=
    have hw : StrictMono fun x ↦ (w (c x)).1 x := fun x y hxy ↦ by
      rcases (hc hxy.le).eq_or_lt with h | h
      · simpa only [h] using (w (c y)).1.strictMono hxy
      · exact hc.reflect_lt (by rwa [(w (c x)).2 x, (w (c y)).2 y])
    hw.orderIsoOfRightInverse _ (fun x ↦ (w (c x))⁻¹.1 x) fun x ↦ by
      simp only [(w (c x))⁻¹.2 x]
      exact RelIso.apply_inv_self _ x
  map_one' := rfl
  map_mul' u v := by
    ext x
    change (u (c x)).1 ((v (c x)).1 x) = (u (c ((v (c x)).1 x))).1 ((v (c x)).1 x)
    rw [(v (c x)).2 x]

/-- An order automorphism supported in the fibre of `c` over `i` is glued from its own values
over `i` and the identity elsewhere. -/
private lemma glue_mulSingle {α ι : Type*} [LinearOrder α] [LinearOrder ι] {c : α → ι}
    (hc : Monotone c) {i : ι} {J : Set α} (hJ : ∀ x ∈ J, c x = i) {e : α ≃o α}
    (he : ∀ x ∉ J, e x = x) : ∃ e' : fibrewise c, glue hc (Pi.mulSingle i e') = e := by
  have hmem (x) (hx : x ∈ J) : e x ∈ J := by
    by_contra h
    exact h (by rwa [e.injective (he _ h)])
  refine ⟨⟨e, fun x ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ J
    · rw [hJ x hx, hJ _ (hmem x hx)]
    · rw [he x hx]
  · ext x
    change (Pi.mulSingle (M := fun _ ↦ fibrewise c) i _ (c x)).1 x = _
    by_cases hx : c x = i
    · rw [hx, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hx, he x (mt (hJ x) hx)]
      rfl

/-! ### Actions of the increasing homeomorphisms of the line on `ℕ` -/

private lemma addRight_pow (t : ℝ) (n : ℕ) :
    (OrderIso.addRight t : ℝ ≃o ℝ) ^ n = OrderIso.addRight (n * t) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    ext x
    rw [pow_succ', ih]
    simp only [RelIso.mul_apply, OrderIso.addRight_apply]
    push_cast
    ring

/-- If `ℝ ≃o ℝ` acts on `ℕ`, then the translation by some `t ≥ 1` fixes `y`. -/
private lemma exists_addRight_mem (F : (ℝ ≃o ℝ) →* Equiv.Perm ℕ) (y : ℕ) :
    ∃ t : ℝ, 1 ≤ t ∧ OrderIso.addRight t ∈ fixer F y := by
  obtain ⟨r, s, hrs, hne⟩ := Function.not_injective_iff.1
    (not_injective_uncountable_countable fun r : ℝ ↦ F (OrderIso.addRight r) y)
  wlog h : r < s generalizing r s
  · exact this s r hrs.symm hne.symm (lt_of_le_of_ne (not_lt.1 h) hne.symm)
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / (s - r))
  refine ⟨N * (s - r), (div_le_iff₀ (sub_pos.2 h)).1 hN, ?_⟩
  rw [← addRight_pow]
  refine pow_mem ?_ N
  have hsr : (OrderIso.addRight (s - r) : ℝ ≃o ℝ) =
      (OrderIso.addRight r)⁻¹ * OrderIso.addRight s := by
    rw [eq_inv_mul_iff_mul_eq]
    ext x
    simp [add_assoc]
  change F _ y = y
  rw [hsr, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
  exact hrs.symm

/-- If `ℝ ≃o ℝ` acts on `ℕ`, then the commutator of any two elements that are the identity outside
`(0, 1)` fixes `y`. -/
private lemma commutator_mem (F : (ℝ ≃o ℝ) →* Equiv.Perm ℕ) (y : ℕ) {a b : ℝ ≃o ℝ}
    (ha : ∀ x ∉ Set.Ioo (0 : ℝ) 1, a x = x) (hb : ∀ x ∉ Set.Ioo (0 : ℝ) 1, b x = x) :
    ⁅a, b⁆ ∈ fixer F y := by
  obtain ⟨t, ht, hmem⟩ := exists_addRight_mem F y
  have ht0 : 0 < t := one_pos.trans_le ht
  have hc : Monotone fun x : ℝ ↦ ⌊x / t⌋₊ := fun x z h ↦
    Nat.floor_mono (div_le_div_of_nonneg_right h ht0.le)
  obtain ⟨i, h⟩ := exists_mulSingle (F.comp (glue hc)) y
  have hσ := pow_mem hmem i
  set σ : ℝ ≃o ℝ := OrderIso.addRight t ^ i with hσdef
  have key (e : ℝ ≃o ℝ) (he : ∀ x ∉ Set.Ioo (0 : ℝ) 1, e x = x) :
      ∃ e' : fibrewise fun x : ℝ ↦ ⌊x / t⌋₊, glue hc (Pi.mulSingle i e') = σ * e * σ⁻¹ := by
    refine glue_mulSingle hc (J := σ '' Set.Ioo 0 1) ?_ fun x hx ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : σ x / t = x / t + i := by
        rw [hσdef, addRight_pow, OrderIso.addRight_apply]
        field_simp
      change ⌊σ x / t⌋₊ = i
      rw [hx', Nat.floor_add_natCast (div_nonneg hx.1.le ht0.le),
        Nat.floor_eq_zero.2 ((div_lt_one ht0).2 (hx.2.trans_le ht)), zero_add]
    · have hx' : σ⁻¹ x ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hx ⟨_, h, RelIso.apply_inv_self σ x⟩
      rw [RelIso.mul_apply, RelIso.mul_apply, he _ hx', RelIso.apply_inv_self]
  obtain ⟨a', ha'⟩ := key a ha
  obtain ⟨b', hb'⟩ := key b hb
  have hab : ((glue hc).comp (MonoidHom.mulSingle _ i)) ⁅a', b'⁆ = σ * ⁅a, b⁆ * σ⁻¹ := by
    rw [map_commutatorElement, conjugate_commutatorElement, ← ha', ← hb']
    rfl
  have hab' : σ * ⁅a, b⁆ * σ⁻¹ ∈ fixer F y := hab ▸ h a' b'
  exact (Subgroup.mul_mem_cancel_left _ hσ).1
    ((Subgroup.mul_mem_cancel_right _ (inv_mem hσ)).1 hab')

/-- Some two elements of `ℝ ≃o ℝ` that are the identity outside `(0, 1)` do not commute. -/
private lemma exists_commutator_ne_one :
    ∃ a b : ℝ ≃o ℝ, (∀ x ∉ Set.Ioo (0 : ℝ) 1, a x = x) ∧ (∀ x ∉ Set.Ioo (0 : ℝ) 1, b x = x) ∧
      ⁅a, b⁆ ≠ 1 := by
  have hs : StrictMono fun x : ℝ ↦ min x (max (x / 2) ((3 * x - 1) / 2)) := by
    intro x z h
    simp only [lt_min_iff, min_lt_iff, max_lt_iff, lt_max_iff]
    grind
  let a : ℝ ≃o ℝ := hs.orderIsoOfRightInverse _ (fun x ↦ max x (min (2 * x) ((2 * x + 1) / 3)))
    fun x ↦ by grind
  let δ : ℝ ≃o ℝ := OrderIso.mulLeft₀ 2 two_pos
  have ha (x : ℝ) : a x = min x (max (x / 2) ((3 * x - 1) / 2)) := rfl
  have ha' (x : ℝ) (hx : x ∉ Set.Ioo (0 : ℝ) 1) : a x = x := by
    rw [ha]
    grind
  have hb (x : ℝ) : (δ⁻¹ * a * δ) x = 2⁻¹ * a (2 * x) := rfl
  refine ⟨a, δ⁻¹ * a * δ, ha', fun x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [hb, ha']
    · simp
    · grind
  · have h' : a ((δ⁻¹ * a * δ) (1 / 2)) = (δ⁻¹ * a * δ) (a (1 / 2)) :=
      DFunLike.congr_fun (commutatorElement_eq_one_iff_mul_comm.1 h) _
    norm_num [hb, ha] at h'

/-! ### A separable metrizable group topology on the increasing homeomorphisms of the line -/

/-- The topology of pointwise convergence at the rational numbers. -/
private abbrev ratTopology : TopologicalSpace (ℝ ≃o ℝ) :=
  .induced (fun f (q : ℚ) ↦ f q) inferInstance

private lemma isTopologicalGroup : @IsTopologicalGroup (ℝ ≃o ℝ) ratTopology _ := by
  let _ := ratTopology
  have hev (q : ℚ) : Continuous fun f : ℝ ≃o ℝ ↦ f q :=
    (continuous_apply q).comp
      (continuous_induced_dom (f := fun (f : ℝ ≃o ℝ) (q : ℚ) ↦ f q))
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · refine continuous_induced_rng.2 (continuous_pi fun q ↦ continuous_iff_continuousAt.2
      fun ⟨f, g⟩ ↦ tendsto_order.2 ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩)
    · obtain ⟨p, hp, hpq⟩ := exists_rat_btwn (f.symm_apply_lt.2 hu)
      filter_upwards [(isOpen_lt continuous_const ((hev q).comp continuous_snd)).mem_nhds hpq,
        (isOpen_lt continuous_const ((hev p).comp continuous_fst)).mem_nhds
          (f.symm_apply_lt.1 hp)] with z h₁ h₂
      exact lt_trans h₂ (z.1.strictMono h₁)
    · obtain ⟨p, hpq, hp⟩ := exists_rat_btwn (f.lt_symm_apply.2 hu)
      filter_upwards [(isOpen_lt ((hev q).comp continuous_snd) continuous_const).mem_nhds hpq,
        (isOpen_lt ((hev p).comp continuous_fst) continuous_const).mem_nhds
          (f.lt_symm_apply.1 hp)] with z h₁ h₂
      exact lt_trans (z.1.strictMono h₁) h₂
  · refine continuous_induced_rng.2 (continuous_pi fun q ↦ continuous_iff_continuousAt.2
      fun f ↦ tendsto_order.2 ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩)
    · obtain ⟨p, hup, hp⟩ := exists_rat_btwn hu
      filter_upwards [(isOpen_lt (hev p) continuous_const).mem_nhds (f.lt_symm_apply.1 hp)]
        with g hg
      exact hup.trans (g.lt_symm_apply.2 hg)
    · obtain ⟨p, hp, hup⟩ := exists_rat_btwn hu
      filter_upwards [(isOpen_lt continuous_const (hev p)).mem_nhds (f.symm_apply_lt.1 hp)]
        with g hg
      exact (g.symm_apply_lt.2 hg).trans hup

private lemma metrizableSpace : @TopologicalSpace.MetrizableSpace (ℝ ≃o ℝ) ratTopology := by
  let _ := ratTopology
  refine Topology.IsEmbedding.metrizableSpace (f := fun (f : ℝ ≃o ℝ) (q : ℚ) ↦ f q)
    ⟨⟨rfl⟩, fun f g h ↦ DFunLike.coe_injective ?_⟩
  exact Rat.denseRange_cast.equalizer f.continuous g.continuous h

private lemma separableSpace : @TopologicalSpace.SeparableSpace (ℝ ≃o ℝ) ratTopology := by
  let _ := ratTopology
  have : SecondCountableTopology (ℝ ≃o ℝ) :=
    TopologicalSpace.secondCountableTopology_induced ..
  infer_instance

/--
**Separable metrizable groups need not embed in the infinite symmetric group.** Some group $G$ has
a metrizable and separable topology for which multiplication and inversion are continuous, while
no group homomorphism from $G$ to $\mathrm{Sym}(\mathbb{N})$, the group of all permutations of the
natural numbers, is injective. This is the negation of the claim of Kourovka Problem 18.36.

Source:
E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook,
21st issue (2026), Problem 18.36 (J. D. Dixon) (not read; unverified); resolution: C. Rosendal and
S. Solecki, Israel J. Math. 162 (2007), 349-371, who obtain an uncountable connected Polish group
whose only homomorphism to Sym(ℕ) is the trivial one; see also A. Kaïchouh and F. Le Maître, Bull.
London Math. Soc. 47 (2015), 996-1009 (S. Corson, letter of 5 June 2024).
-/
theorem separableMetrizableGroupEmbedsInSym_refuted :
    ¬ separableMetrizableGroupEmbedsInSym := by
  intro h
  obtain ⟨F, hF⟩ := h (ℝ ≃o ℝ) ⟨_, isTopologicalGroup, metrizableSpace, separableSpace⟩
  obtain ⟨a, b, ha, hb, hab⟩ := exists_commutator_ne_one
  have hF' : F ⁅a, b⁆ = 1 := Equiv.ext fun y ↦ commutator_mem F y ha hb
  exact hab ((map_eq_one_iff F hF).1 hF')

end MathlibExt.GroupTheory.SeparableMetrizableGroupSymEmbeddingKourovka18Problem36Wanted
