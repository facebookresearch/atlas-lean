/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.Atoms.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# Changing generators with one spare slot

Represent a tuple by a linear map from a free left module. Precomposing with a shear either
adds a combination of the other entries to the first or uses the first to correct the others.
Over a finite module, induction modulo a simple submodule brings the tuple to any prescribed
generating tuple with a zero slot. For a module finite over the integers, we first work modulo
`m(m+1)` to choose a suitable first entry. In the quotient by this entry we free a slot to
insert a fixed element, then work modulo that element to reach a common tuple.
-/

noncomputable section

namespace MathlibExt.GroupTheory.RelationCover

open Function Submodule

variable {R M E : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup E] [Module R E]

private def row (a : M) (b : E →ₗ[R] M) : R × E →ₗ[R] M :=
  (LinearMap.id.smulRight a).coprod b

private lemma row_apply (a : M) (b : E →ₗ[R] M) (z : R × E) :
    row a b z = z.1 • a + b z.2 := rfl

private lemma split_row (f : R × E →ₗ[R] M) : ∃ a b, f = row a b := by
  refine ⟨f (1, 0), f.comp (LinearMap.inr R R E), ?_⟩
  apply LinearMap.ext
  rintro ⟨r, x⟩
  change f (r, x) = r • f (1, 0) + f (0, x)
  rw [← map_smul, ← map_add]
  simp

private lemma change_first (a c : M) (b : E →ₗ[R] M) (h : c - a ∈ LinearMap.range b) :
    ∃ e : (R × E) ≃ₗ[R] R × E, ∀ z, row a b (e z) = row c b z := by
  obtain ⟨x, hx⟩ := h
  refine ⟨(LinearEquiv.refl R R).skewProd (.refl R E) (LinearMap.id.smulRight x), ?_⟩
  rintro ⟨r, y⟩
  change r • a + b (y + r • x) = r • c + b y
  rw [map_add, map_smul, hx, smul_sub]
  abel

private lemma change_tail [Module.Projective R E] (a : M) (b c : E →ₗ[R] M)
    (h : ∀ x, c x - b x ∈ R ∙ a) :
    ∃ e : (R × E) ≃ₗ[R] R × E, ∀ z, row a b (e z) = row a c z := by
  let p : R →ₗ[R] ↥(R ∙ a) := (LinearMap.id.smulRight a).codRestrict _
    fun r => mem_span_singleton.mpr ⟨r, rfl⟩
  have hp : Surjective p := by
    rintro ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hy
    exact ⟨r, rfl⟩
  obtain ⟨l, hl⟩ := Module.projective_lifting_property p ((c - b).codRestrict _ h) hp
  let s := LinearEquiv.prodComm R R E
  refine ⟨s.trans (((LinearEquiv.refl R E).skewProd (.refl R R) l).trans s.symm), ?_⟩
  rintro ⟨r, x⟩
  have hx : l x • a = c x - b x := congrArg Subtype.val (DFunLike.congr_fun hl x)
  change (r + l x) • a + b x = r • a + c x
  rw [add_smul, hx, add_assoc, sub_add_cancel]

private lemma tail_surjective {b : E →ₗ[R] M} (h : Surjective (row 0 b)) : Surjective b := by
  intro y
  obtain ⟨⟨r, x⟩, hx⟩ := h y
  exact ⟨x, by simpa [row_apply] using hx⟩

-- After reduction modulo S the first entry lies in S. Make it a generator of S, use it
-- to correct the tail, and only then clear it.
private lemma correct_atom [Module.Projective R E] (S : Submodule R M) (hs : IsAtom S)
    (a : M) (b c : E →ₗ[R] M) (hf : Surjective (row a b)) (hc : Surjective c)
    (ha : a ∈ S) (hb : ∀ x, c x - b x ∈ S) :
    ∃ e : (R × E) ≃ₗ[R] R × E, ∀ z, row a b (e z) = c z.2 := by
  obtain ⟨u, hu, hne, hdiff⟩ : ∃ u ∈ S, u ≠ 0 ∧ u - a ∈ LinearMap.range b := by
    by_cases h : a = 0
    · subst a
      obtain ⟨u, hu, hne⟩ := S.ne_bot_iff.mp hs.ne_bot
      exact ⟨u, hu, hne, tail_surjective hf _⟩
    exact ⟨a, ha, h, by simp⟩
  have heq : R ∙ u = S := (hs.le_iff_eq (by simpa using hne)).mp
    (span_le.mpr <| Set.singleton_subset_iff.mpr hu)
  obtain ⟨e, he⟩ := change_first a u b hdiff
  obtain ⟨d, hd⟩ := change_tail u b c (by rw [heq]; exact hb)
  obtain ⟨l, hl⟩ := change_first u 0 c (hc _)
  exact ⟨(l.trans d).trans e, fun z => by simp [he, hd, hl, row_apply]⟩

private lemma finite_moves [Module.Projective R E] [Finite M]
    (f : R × E →ₗ[R] M) (c : E →ₗ[R] M) (hf : Surjective f) (hc : Surjective c) :
    ∃ e : (R × E) ≃ₗ[R] R × E, ∀ z, f (e z) = c z.2 := by
  classical
  induction hn : Nat.card M using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    cases subsingleton_or_nontrivial M with
    | inl h => exact ⟨.refl _ _, fun _ => Subsingleton.elim ..⟩
    | inr h =>
      let : Finite (Submodule R M) := Finite.of_injective (fun S => (S : Set M))
        SetLike.coe_injective
      obtain ⟨S, hs⟩ := IsAtomic.exists_atom (α := Submodule R M)
      let := Fintype.ofFinite M
      have hlt : Nat.card (M ⧸ S) < n := by
        rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        apply Fintype.card_lt_of_surjective_not_injective S.mkQ S.mkQ_surjective
        obtain ⟨x, hx, hne⟩ := S.ne_bot_iff.mp hs.ne_bot
        exact fun hi => hne (hi ((Quotient.mk_eq_zero S |>.mpr hx).trans (map_zero S.mkQ).symm))
      obtain ⟨e, he⟩ := ih _ hlt (S.mkQ.comp f) (S.mkQ.comp c)
        (S.mkQ_surjective.comp hf) (S.mkQ_surjective.comp hc) rfl
      obtain ⟨a, b, hab⟩ := split_row (f.comp e.toLinearMap)
      have hrow (z) : f (e z) = row a b z := DFunLike.congr_fun hab z
      have hm (z) : S.mkQ (row a b z) = S.mkQ (c z.2) := by rw [← hrow]; exact he z
      have ha : a ∈ S := (Quotient.mk_eq_zero S).mp (by simpa [row_apply] using hm (1, 0))
      have hb (x) : c x - b x ∈ S := (Submodule.Quotient.eq S).mp (by
        simpa [row_apply] using (hm (0, x)).symm)
      obtain ⟨d, hd⟩ := correct_atom S hs a b c (hab ▸ show Surjective (f.comp e.toLinearMap)
        from hf.comp e.surjective) hc ha hb
      exact ⟨d.trans e, fun z => (hrow _).trans (hd z)⟩

-- If the image covers M modulo m and contains a high power of m times M, it is all of M.
private lemma surjective_of_power (f : E →ₗ[R] M) (m : ℕ)
    (h : ∀ x, ∃ v y, x = f v + m • y) (n : ℕ)
    (hn : ∀ x, m ^ n • x ∈ LinearMap.range f) : Surjective f := by
  induction n with
  | zero => simpa [Surjective] using hn
  | succ n ih =>
    apply ih
    intro x
    obtain ⟨v, y, rfl⟩ := h x
    rw [nsmul_add, ← mul_smul, ← pow_succ]
    exact (LinearMap.range f).add_mem (by exact ⟨m ^ n • v, map_nsmul f _ _⟩) (hn y)

-- A cyclic multiple of a finite module can be absorbed into one of the remaining entries.
-- A repetition in the sequence of powers on that entry suffices: after multiplying by m^i
-- its old value cancels, leaving m^(i+1) times the cyclic generator.
private lemma patch [Finite M] (m : ℕ) (g : M) (hg : ∀ x, ∃ r : R, m • x = r • g)
    (f : E →ₗ[R] M) (hf : ∀ x, ∃ v y, x = f v + m • y)
    (l : E →ₗ[R] R) (w : E) (hw : l w = 1) : ∃ p : E →ₗ[R] M, Surjective p := by
  obtain ⟨i, j, hlt, he⟩ : ∃ i j : ℕ, i < j ∧ m ^ i • f w = m ^ j • f w := by
    obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => m ^ n • f w
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨i, j, hlt, h⟩
    · exact ⟨j, i, hlt, h.symm⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  let p := f - (m ^ (k + 1)) • f + l.smulRight (m • g)
  have hp (v) : p v = f v - m ^ (k + 1) • f v + l v • m • g := rfl
  have hpow : p (m ^ i • w) = m ^ (i + 1) • g := by
    rw [map_nsmul, hp, hw, one_smul, nsmul_add, nsmul_sub, ← mul_smul, ← pow_add,
      ← Nat.add_assoc, ← he, sub_self, zero_add, pow_succ, mul_smul]
  refine ⟨p, surjective_of_power p m ?_ (i + 1 + 1) ?_⟩
  · intro x
    obtain ⟨v, y, rfl⟩ := hf x
    refine ⟨v, y + m ^ k • f v - l v • g, ?_⟩
    rw [hp, pow_succ', mul_smul, nsmul_sub, nsmul_add, smul_comm (l v) m]
    abel
  · intro x
    obtain ⟨r, hr⟩ := hg x
    refine ⟨r • m ^ i • w, ?_⟩
    rw [map_smul, hpow, pow_succ m (i + 1), mul_smul, hr, smul_comm]

private lemma finite_of_killed [Module.Finite ℤ M] (r : ℤ) (hr : r ≠ 0)
    (h : ∀ x : M, r • x = 0) : Finite M :=
  Module.finite_of_fg_torsion M fun x => ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, h x⟩

private lemma finite_of_divisible [Module.Finite ℤ M] (m : ℕ) (hm : 0 < m)
    (h : ∀ x : M, ∃ y, x = (m + 1) • y) : Finite M := by
  let I : Ideal ℤ := Ideal.span {↑(m + 1 : ℕ)}
  have ht : (⊤ : Submodule ℤ M) ≤ I • (⊤ : Submodule ℤ M) := by
    intro x _
    obtain ⟨y, rfl⟩ := h x
    rw [← Nat.cast_smul_eq_nsmul ℤ]
    exact smul_mem_smul (Ideal.mem_span_singleton.mpr dvd_rfl) (mem_top : y ∈ (⊤ : Submodule ℤ M))
  obtain ⟨r, hr, hk⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I _
    Module.Finite.fg_top ht
  refine finite_of_killed r ?_ (fun x => hk x mem_top)
  intro hzero
  have hd : (↑(m + 1 : ℕ) : ℤ) ∣ (↑(1 : ℕ) : ℤ) := by
    simpa [hzero] using (Ideal.mem_span_singleton.mp hr)
  have := Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp hd)
  omega

variable (m : ℕ) (g a u : M) (b : E →ₗ[R] M)

-- The two congruences give generation modulo m and modulo m+1, respectively.
private lemma approx_first (hf : Surjective (row u b)) (h : ∃ y, u - a = m • y)
    (x : M) : ∃ z y, x = row a b z + m • y := by
  obtain ⟨⟨r, v⟩, rfl⟩ := hf x
  obtain ⟨y, hy⟩ := h
  refine ⟨(r, v), r • y, ?_⟩
  simp only [row_apply, smul_comm m r, ← hy, smul_sub]
  abel

private lemma approx_cyclic (hg : ∀ x, ∃ r : R, m • x = r • g)
    (h : ∃ y, g - a = (m + 1) • y) (x : M) : ∃ r : R, ∃ y, x = r • a + (m + 1) • y := by
  obtain ⟨r, hr⟩ := hg x
  obtain ⟨y, hy⟩ := h
  refine ⟨-r, x - r • y, ?_⟩
  rw [neg_smul, nsmul_sub, smul_comm (m + 1) r, ← hy, smul_sub, succ_nsmul, hr]
  abel

private lemma good_quotient [Module.Finite ℤ M] (hm : 0 < m)
    (hg : ∀ x, ∃ r : R, m • x = r • g) (hf : Surjective (row u b))
    (l : E →ₗ[R] R) (w : E) (hw : l w = 1)
    (hu : ∃ y, u - a = m • y) (ha : ∃ y, g - a = (m + 1) • y) :
    Finite (M ⧸ (R ∙ a)) ∧ ∃ p : E →ₗ[R] M ⧸ (R ∙ a), Surjective p := by
  let q := (R ∙ a).mkQ
  have hq : q a = 0 := (Quotient.mk_eq_zero _).mpr (mem_span_singleton_self _)
  have hfin : Finite (M ⧸ (R ∙ a)) := by
    apply finite_of_divisible m hm
    intro x
    obtain ⟨z, rfl⟩ := (R ∙ a).mkQ_surjective x
    obtain ⟨r, y, rfl⟩ := approx_cyclic m g a hg ha z
    exact ⟨q y, by change q _ = _; rw [map_add, map_smul, hq, smul_zero, zero_add, map_nsmul]⟩
  refine ⟨hfin, patch m (q g) ?_ (q.comp b) ?_ l w hw⟩
  · intro x
    obtain ⟨z, rfl⟩ := (R ∙ a).mkQ_surjective x
    obtain ⟨r, hr⟩ := hg z
    exact ⟨r, by change m • q z = _; rw [← map_nsmul, hr, map_smul]⟩
  · intro x
    obtain ⟨z, rfl⟩ := (R ∙ a).mkQ_surjective x
    obtain ⟨v, y, rfl⟩ := approx_first m a u b hf hu z
    refine ⟨v.2, q y, ?_⟩
    change q _ = _
    rw [row_apply, map_add, map_add, map_smul, hq, smul_zero, zero_add, map_nsmul]
    rfl

private def swapHeads : (R × R × E) ≃ₗ[R] R × R × E :=
  (LinearEquiv.prodAssoc R R R E).symm.trans
    (((LinearEquiv.prodComm R R R).prodCongr (.refl R E)).trans (.prodAssoc R R R E))

variable [Module.Projective R E]

-- Keep the first entry fixed. The other entries can be brought to prescribed lifts with
-- one spare slot whenever the quotient by the first entry is finite.
private lemma align (f : R × R × E →ₗ[R] M) (hf : Surjective f) (ha : f (1, 0) = a)
    [Finite (M ⧸ (R ∙ a))] (hb : Surjective ((R ∙ a).mkQ.comp b)) :
    ∃ e : (R × R × E) ≃ₗ[R] R × R × E, ∀ z, f (e z) = row a (row 0 b) z := by
  classical
  let q := (R ∙ a).mkQ
  obtain ⟨a', t, rfl⟩ := split_row f
  have h : a' = a := by simpa [row_apply] using ha
  subst a'
  have hq : q a = 0 := (Quotient.mk_eq_zero _).mpr (mem_span_singleton_self _)
  have ht : Surjective (q.comp t) := by
    intro y
    obtain ⟨x, rfl⟩ := (R ∙ a).mkQ_surjective y
    obtain ⟨⟨r, v⟩, rfl⟩ := hf x
    refine ⟨v, ?_⟩
    change q (t v) = q (r • a + t v)
    rw [map_add, map_smul, hq, smul_zero, zero_add]
  obtain ⟨e, he⟩ := finite_moves (q.comp t) (q.comp b) ht hb
  obtain ⟨d, hd⟩ := change_tail a (t.comp e.toLinearMap) (row 0 b) (by
    intro x
    apply (Submodule.Quotient.eq _).mp
    rw [row_apply, smul_zero, zero_add]
    exact (he x).symm)
  exact ⟨d.trans ((LinearEquiv.refl R R).prodCongr e), hd⟩

private lemma insert (f : R × R × E →ₗ[R] M) (hf : Surjective f) (ha : f (1, 0) = a)
    [Finite (M ⧸ (R ∙ a))] (hp : ∃ p : E →ₗ[R] M ⧸ (R ∙ a), Surjective p) (c : M) :
    ∃ e : (R × R × E) ≃ₗ[R] R × R × E, f (e (1, 0)) = c := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨v, hv⟩ := Module.projective_lifting_property _ p (R ∙ a).mkQ_surjective
  obtain ⟨e, he⟩ := align a v f hf ha (hv.symm ▸ hp)
  have hs (z) : f (e (swapHeads z)) = row 0 (row a v) z := by
    rw [he]
    change z.2.1 • a + (z.1 • (0 : M) + v z.2.2) = z.1 • (0 : M) + (z.2.1 • a + v z.2.2)
    simp
  have hsurj : Surjective (row a v) := by
    apply tail_surjective
    intro x
    obtain ⟨z, rfl⟩ := (hf.comp (e.surjective.comp swapHeads.surjective)) x
    exact ⟨z, (hs z).symm⟩
  obtain ⟨d, hd⟩ := change_first 0 c (row a v) (hsurj _)
  refine ⟨d.trans (swapHeads.trans e), ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hs, hd]
  simp [row_apply]

private lemma find_first [Module.Finite ℤ M] (hm : 0 < m)
    (hg : ∀ x, ∃ r : R, m • x = r • g) (hb : Surjective (row u b))
    (c : M) (hu : ∃ y, u - c = m • y) (hc : ∃ y, g - c = (m + 1) • y)
    (f : R × R × E →ₗ[R] M) (hf : Surjective f) :
    ∃ e : (R × R × E) ≃ₗ[R] R × R × E,
      (∃ y, u - f (e (1, 0)) = m • y) ∧ ∃ y, g - f (e (1, 0)) = (m + 1) • y := by
  classical
  let n := m * (m + 1)
  let S := LinearMap.range (n • (LinearMap.id : M →ₗ[R] M))
  have hfin : Finite (M ⧸ S) := by
    have hn : 0 < n := Nat.mul_pos hm (Nat.succ_pos m)
    apply finite_of_killed (n : ℤ) (by exact_mod_cast hn.ne')
    intro x
    obtain ⟨y, rfl⟩ := S.mkQ_surjective x
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul]
    exact (Quotient.mk_eq_zero S).mpr ⟨y, rfl⟩
  have hsurj : Surjective (S.mkQ.comp (row c b)) := by
    intro y
    obtain ⟨x, rfl⟩ := S.mkQ_surjective y
    obtain ⟨v, z, rfl⟩ := approx_first m c u b hb hu x
    obtain ⟨r, t, rfl⟩ := approx_cyclic m g c hg hc z
    refine ⟨v + m • (r, (0 : E)), ?_⟩
    apply Eq.symm
    apply (Submodule.Quotient.eq S).mpr
    refine ⟨t, ?_⟩
    change (m * (m + 1)) • t = _ - row c b _
    rw [map_add, map_nsmul, row_apply c b (r, 0), mul_smul, nsmul_add]
    simp only [map_zero, add_zero]
    abel
  obtain ⟨e, he⟩ := finite_moves (S.mkQ.comp f) (S.mkQ.comp (row c b))
    (S.mkQ_surjective.comp hf) hsurj
  let d := (swapHeads : (R × R × E) ≃ₗ[R] _).trans e
  have hdiff : c - f (d (1, 0)) ∈ S := by
    apply (Submodule.Quotient.eq S).mp
    have h := (he (0, 1, 0)).symm
    simp only [LinearMap.comp_apply, row_apply, one_smul, map_zero, add_zero] at h
    exact h
  obtain ⟨z, hz⟩ := hdiff
  change (m * (m + 1)) • z = c - f (d (1, 0)) at hz
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hc
  refine ⟨d, ⟨x + (m + 1) • z, ?_⟩, y + m • z, ?_⟩
  · rw [nsmul_add, ← hx, ← mul_smul, hz, sub_add_sub_cancel]
  · rw [nsmul_add, ← hy, ← mul_smul, Nat.mul_comm, hz, sub_add_sub_cancel]

/-- Let `M` be finitely generated as an abelian group and a left `R`-module. Suppose `R × E`
can generate `M`, where `E` is projective and has a free summand of rank one. If some cyclic
submodule contains `mM` for a positive integer `m`, any two surjections from `R × R × E` to
`M` differ by a linear automorphism of their source. -/
public theorem exists_equiv_of_cyclic_multiple [Module.Finite ℤ M] (hm : 0 < m)
    (hg : ∀ x, ∃ r : R, m • x = r • g) (t : R × E →ₗ[R] M) (ht : Surjective t)
    (l : E →ₗ[R] R) (w : E) (hw : l w = 1)
    (f f' : R × R × E →ₗ[R] M) (hf : Surjective f) (hf' : Surjective f') :
    ∃ e : (R × R × E) ≃ₗ[R] R × R × E, ∀ z, f (e z) = f' z := by
  obtain ⟨u, b, rfl⟩ := split_row t
  let c := (m + 1) • u - m • g
  have hu : ∃ y, u - c = m • y := ⟨g - u, by unfold c; rw [succ_nsmul, nsmul_sub]; abel⟩
  have hc : ∃ y, g - c = (m + 1) • y := ⟨g - u, by unfold c; rw [nsmul_sub, succ_nsmul g]; abel⟩
  obtain ⟨hfin, p, hp⟩ := good_quotient m g c u b hm hg ht l w hw hu hc
  obtain ⟨v, hv⟩ := Module.projective_lifting_property _ p (R ∙ c).mkQ_surjective
  have normalize (F : R × R × E →ₗ[R] M) (hF : Surjective F) :
      ∃ e : (R × R × E) ≃ₗ[R] R × R × E, ∀ z, F (e z) = row c (row 0 v) z := by
    obtain ⟨e, h₁, h₂⟩ := find_first m g u b hm hg ht c hu hc F hF
    obtain ⟨hfinite, hgen⟩ := good_quotient m g _ u b hm hg ht l w hw h₁ h₂
    obtain ⟨d, hd⟩ := insert _ (F.comp e.toLinearMap) (hF.comp e.surjective) rfl hgen c
    obtain ⟨k, hk⟩ := align c v (F.comp (d.trans e).toLinearMap)
      (hF.comp (d.trans e).surjective) hd (hv.symm ▸ hp)
    exact ⟨k.trans (d.trans e), hk⟩
  obtain ⟨e, he⟩ := normalize f hf
  obtain ⟨d, hd⟩ := normalize f' hf'
  exact ⟨d.symm.trans e, fun z => by rw [LinearEquiv.trans_apply, he, ← hd, d.apply_symm_apply]⟩

end MathlibExt.GroupTheory.RelationCover
