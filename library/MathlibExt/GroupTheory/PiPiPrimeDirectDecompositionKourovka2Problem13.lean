/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Torsion
import MathlibExt.GroupTheory.BoundedBurnside.ClassCyclic
import MathlibExt.GroupTheory.BoundedBurnsideProblem
import MathlibExt.GroupTheory.FreeGroup.CyclicEnds
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.Order.Units
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# A periodic group without a decomposition into two prime parts

We lift the successive rotation quotients of the bounded Burnside construction through a
central extension with kernel of order two. The lifts of one rotation are prescribed so
that an odd power of a commutator is the surviving involution.
-/

namespace MathlibExt.GroupTheory.PiPiPrimeDirectDecompositionKourovka2Problem13Wanted

open MathlibExt.GroupTheory.BoundedBurnside
open Subgroup

/-! ### Choosing equivariant lifts

A local subgroup above an index maps onto its rotation subgroup and misses the kernel.
Choose just one such lift per orbit. The stabilizer of the index centralizes every lift
of a rotation, so transport to the rest of the orbit is independent of the transporter.
-/

section Lift

variable {G Γ I : Type} [Group G] [Group Γ] [MulAction G I] [MulAction Γ I]
  {D : I → I → I → ℝ} {θ T : ℝ} {R : I → Subgroup Γ} {o : I} {p : G →* Γ}

private def Covers (p : G →* Γ) (B : Subgroup Γ) (A : Subgroup G) : Prop :=
  A.map p = B ∧ ∀ x ∈ A, p x = 1 → x = 1

private theorem Covers.proj {B : Subgroup Γ} {A : Subgroup G} (h : Covers p B A)
    {x : G} (hx : x ∈ A) : p x ∈ B := h.1 ▸ mem_map_of_mem p hx

private theorem Covers.conj (H : Rot D θ T R o) (act : ∀ (g : G) (i : I), g • i = p g • i)
    {i : I} {A : Subgroup G} (h : Covers p (R i) A) (g : G) :
    Covers p (R (g • i)) (conjS g A) := by
  constructor
  · apply le_antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      change p (g * x * g⁻¹) ∈ _
      rw [map_mul, map_mul, map_inv, act]
      exact H.conj _ _ _ (h.proj hx)
    · intro y hy
      rw [act] at hy
      have hm := H.conj (p g)⁻¹ _ _ hy
      rw [inv_smul_smul, inv_inv, ← h.1] at hm
      obtain ⟨x, hx, he⟩ := mem_map.mp hm
      refine ⟨g * x * g⁻¹, ⟨x, hx, rfl⟩, ?_⟩
      rw [map_mul, map_mul, map_inv, he]
      group
  · rintro _ ⟨x, hx, rfl⟩ he
    change p (g * x * g⁻¹) = 1 at he
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at he
    change g * x * g⁻¹ = 1
    rw [h.2 x hx he, mul_one, mul_inv_cancel]

private theorem transport (H : Rot D θ T R o) (act : ∀ (g : G) (i : I), g • i = p g • i)
    (central : ∀ i (g x : G), g • i = i → p x ∈ R i → Commute g x)
    (a : I) (w : G) (localLift : ∀ i, ∃ A, Covers p (R i) A ∧ (i = a → w ∈ A)) :
    ∃ S : I → Subgroup G, (∀ i, Covers p (R i) (S i)) ∧ w ∈ S a ∧
      ∀ (g : G) i x, x ∈ S i → g * x * g⁻¹ ∈ S (g • i) := by
  let _ : Nonempty I := ⟨a⟩
  classical
  choose B hb hw using localLift
  let pick := fun s : Set I => if a ∈ s then a else Classical.epsilon fun i => i ∈ s
  let rep := fun i => pick (MulAction.orbit G i)
  have hm (i : I) : rep i ∈ MulAction.orbit G i := by
    unfold rep pick
    split
    · assumption
    · exact Classical.epsilon_spec ⟨i, MulAction.mem_orbit_self i⟩
  have hrep (g : G) (i : I) : rep (g • i) = rep i := by simp [rep]
  have ha : rep a = a := by simp [rep, pick, MulAction.mem_orbit_self]
  have move (i : I) : ∃ g : G, g • rep i = i :=
    MulAction.orbit_eq_iff.mp (MulAction.orbit_eq_iff.mpr (hm i)).symm
  choose t ht using move
  let S := fun i => conjS (t i) (B (rep i))
  have place (i : I) (g : G) (hg : g • rep i = i) (x : G) (hx : x ∈ B (rep i)) :
      g * x * g⁻¹ ∈ S i := by
    have hf : ((t i)⁻¹ * g) • rep i = rep i := by
      rw [mul_smul, hg]
      simpa only [ht] using inv_smul_smul (t i) (rep i)
    have hc := central (rep i) _ x hf ((hb _).proj hx)
    apply mem_conjS.mpr
    rw [show (t i)⁻¹ * (g * x * g⁻¹) * t i = ((t i)⁻¹ * g) * x * ((t i)⁻¹ * g)⁻¹ by group,
      hc.eq, mul_inv_cancel_right]
    exact hx
  refine ⟨S, fun i => ?_, ?_, ?_⟩
  · have h := (hb (rep i)).conj H act (t i)
    rwa [ht] at h
  · simpa using place a 1 (by rw [one_smul, ha]) w (hw _ ha)
  · rintro g i _ ⟨x, hx, rfl⟩
    have h := place (g • i) (g * t i) (by rw [hrep, mul_smul, ht]) x (by rwa [hrep])
    change g * (t i * x * (t i)⁻¹) * g⁻¹ ∈ S (g • i)
    simpa only [mul_inv_rev, mul_assoc] using h

private theorem upstairs (H : Rot D θ T R o) (act : ∀ (g : G) (i : I), g • i = p g • i)
    {S : I → Subgroup G} (hs : ∀ i, Covers p (R i) (S i))
    (hc : ∀ (g : G) i x, x ∈ S i → g * x * g⁻¹ ∈ S (g • i)) : Rot D θ T S o where
  θ_nonneg := H.θ_nonneg
  symm := H.symm
  tri := H.tri
  strong := H.strong
  diag := H.diag
  fin := H.fin
  equiv g y a b := by simp only [act]; exact H.equiv _ _ _ _
  conj := hc
  fix i g hg := by rw [act]; exact H.fix _ _ ((hs i).proj hg)
  base i g hg hn a := by
    rw [act]; exact H.base _ _ ((hs i).proj hg) (fun h => hn ((hs i).2 _ hg h)) (p a)
  rot i g hg hn a ha := by
    rw [act]; exact H.rot _ _ ((hs i).proj hg) (fun h => hn ((hs i).2 _ hg h)) a ha
  big := H.big

private theorem lift_rotations (H : Rot D θ T R o) (act : ∀ (g : G) (i : I), g • i = p g • i)
    (central : ∀ i (g x : G), g • i = i → p x ∈ R i → Commute g x)
    (a : I) (w : G) (localLift : ∀ i, ∃ A, Covers p (R i) A ∧ (i = a → w ∈ A)) :
    ∃ K : Subgroup G, K.Normal ∧ w ∈ K ∧ K.map p = closure {r | ∃ i, r ∈ R i} ∧
      ∀ k ∈ K, p k = 1 → k = 1 := by
  obtain ⟨S, hs, hw, hc⟩ := transport H act central a w localLift
  have h := upstairs H act hs hc
  let U := {r | ∃ i, r ∈ S i}
  refine ⟨closure U, ?_, subset_closure ⟨a, hw⟩, ?_, ?_⟩
  · rw [← normalizer_eq_top_iff, eq_top_iff, le_normalizer_closure_iff]
    rintro g _ x ⟨i, hx⟩
    exact subset_closure ⟨_, hc g i x hx⟩
  · rw [MonoidHom.map_closure]
    congr 1
    ext r
    constructor
    · rintro ⟨x, ⟨i, hx⟩, rfl⟩
      exact ⟨i, (hs i).proj hx⟩
    · rintro ⟨i, hi⟩
      rw [← (hs i).1] at hi
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
      exact ⟨x, ⟨i, hx⟩, rfl⟩
  · intro k hk
    refine h.induction (P := fun g => p g = 1 → g = 1) (fun _ => rfl) ?_ hk
    intro g y r hr hn hy hd _ hg
    have he : g • o = o := by rw [act, hg, one_smul]
    rw [he] at hd
    linarith [h.diag y o hy.ne', h.rot y r hr hn o hy.ne', h.big, h.θ_nonneg]

end Lift

/-! ### Lifting one stage through a central kernel of order two -/

private structure Double {G Γ : Type} [Group G] [Group Γ] (p : G →* Γ) (z : G) : Prop where
  onto : Function.Surjective p
  fiber : ∀ g, p g = 1 ↔ g = 1 ∨ g = z
  central : ∀ g, g * z = z * g
  sq : z ^ 2 = 1
  ne : z ≠ 1

section Step

variable {G Γ : Type} [Group G] [Group Γ] {p : G →* Γ} {z : G}
  {n : ℕ} {L Δ τ ρ : ℝ} {d : Γ → Γ → ℝ}

private theorem trivial_cover (p : G →* Γ) : Covers p ⊥ ⊥ := by
  simp [Covers]

private theorem power_cover (hs : Stage n L Δ τ d) (hc : Const n L Δ τ) {E : Subgroup Γ}
    (he : IsClass d n L E) {x : Γ} (hx : E = zpowers x) (hi : ¬IsOfFinOrder x)
    {t : G} (ht : p t = x ^ n) : Covers p (rotE d n L E) (zpowers t) := by
  constructor
  · rw [MonoidHom.map_zpowers, ht]
    apply le_antisymm
    · exact zpowers_le.mpr (hs.pow_mem_rotE hc he (hx.symm ▸ mem_zpowers x))
    · intro r hr
      obtain ⟨s, h, rfl⟩ := hs.mem_rotE hc he hr
      rw [hx] at h
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp h
      rw [← zpow_natCast (x ^ k), zpow_comm, zpow_natCast]
      exact zpow_mem (mem_zpowers _) _
  · intro g hg hg1
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hg
    rw [map_zpow, ht, ← zpow_natCast, ← zpow_mul] at hg1
    have hk : (n : ℤ) * k = 0 := injective_zpow_iff_not_isOfFinOrder.mpr hi
      (hg1.trans (zpow_zero x).symm)
    have hn : (n : ℤ) ≠ 0 := by exact_mod_cast hc.odd.pos.ne'
    rw [(mul_eq_zero.mp hk).resolve_left hn, zpow_zero]

-- The whole inverse image of a class is abelian, not just the lift of its rotations.
private theorem commute_over (hp : Double p z) (hs : Stage n L Δ τ d) (hc : Const n L Δ τ)
    {E : Subgroup Γ} (he : IsClass d n L E) {x y : G} (hx : p x ∈ E) (hy : p y ∈ E) :
    Commute x y := by
  obtain ⟨g, hg, -⟩ := hs.class_zpowers hc he
  have : IsCyclic E := E.isCyclic_iff_exists_zpowers_eq.mpr ⟨g, hg.symm⟩
  let f := p.subgroupComap E
  have hker : f.ker ≤ center (E.comap p) := by
    intro a ha
    have h : p a = 1 := congrArg Subtype.val (show f a = 1 from ha)
    rw [mem_center_iff]
    intro b
    apply Subtype.ext
    change (b : G) * a = a * (b : G)
    rcases (hp.fiber a).mp h with h | h
    · rw [h, one_mul, mul_one]
    · rw [h, hp.central]
  have hcomm := f.isMulCommutative_of_isCyclic_of_ker_le_center hker
  exact congrArg Subtype.val (hcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)

private def Prescribed (p : G →* Γ) (d : Γ → Γ → ℝ) (n : ℕ) (L : ℝ) (w : G) : Prop :=
  ∃ (i : Ix d n L) (A : Subgroup G), Covers p (Stage.ixRot d n L i) A ∧ w ∈ A

private theorem lifted_kernel (hp : Double p z) (hs : Stage n L Δ τ d) (hc : Scale n L Δ τ ρ)
    {w : G} (hw : Prescribed p d n L w) :
    ∃ K : Subgroup G, K.Normal ∧ w ∈ K ∧ K.map p = rel d n L ∧ ∀ k ∈ K, p k = 1 → k = 1 := by
  let _ : MulAction Γ (Ix d n L) := ixAction hs.lhyp
  let _ : MulAction G (Ix d n L) := MulAction.compHom _ p
  have hang : 2000 * Δ ≤ τ * n := by linarith [hc.L_ge, hc.Δ_ge, hc.ρ_ge, hc.T_ge]
  obtain ⟨D, hD, -⟩ := hs.exists_rot hc.toConst hang
  let R := Stage.ixRot d n L
  have hrel : closure {r | ∃ i, r ∈ R i} = rel d n L := by
    apply le_antisymm ((closure_le _).mpr ?_)
    · refine rel_le.trans (closure_mono ?_)
      rintro _ ⟨E, he, hr⟩
      exact ⟨Ix.cl ⟨E, he⟩, hr⟩
    · rintro r ⟨i, hi⟩
      cases i with
      | pt => exact bot_le (a := rel d n L) hi
      | cl E => exact rotE_le E.1 hi
  obtain ⟨a, A, ha, hw⟩ := hw
  rw [← hrel]
  refine lift_rotations (hD 1) (p := p) (fun _ _ => rfl) ?_ a w ?_
  · rintro (b | ⟨E, he⟩) g x hg hx
    · have h : p x = 1 := mem_bot.mp hx
      rcases (hp.fiber x).mp h with rfl | rfl
      · exact Commute.one_right _
      · exact hp.central g
    · have eq : conjS (p g) E = E := congrArg Subtype.val (Ix.cl.inj hg)
      refine commute_over hp hs hc.toConst he (hs.class_conj hc.toConst he ?_)
        (hs.rotE_le_class hc.toConst he hx)
      intro u hu
      exact eq ▸ (show p g * u * (p g)⁻¹ ∈ conjS (p g) E from ⟨u, hu, rfl⟩)
  · intro i
    by_cases hi : i = a
    · subst i; exact ⟨A, ha, fun _ => hw⟩
    cases i with
    | pt => exact ⟨⊥, trivial_cover p, fun h => (hi h).elim⟩
    | cl E =>
      obtain ⟨x, hx, hi'⟩ := hs.class_zpowers hc.toConst E.2
      obtain ⟨t, ht⟩ := hp.onto (x ^ n)
      exact ⟨_, power_cover hs hc.toConst E.2 hx hi' ht, fun h => (hi h).elim⟩

-- The image of the old central involution is exactly the new nonidentity kernel element.
private theorem descend (hp : Double p z) (K : Subgroup G) [K.Normal]
    (N : Subgroup Γ) [N.Normal] (hmap : K.map p = N)
    (hinj : ∀ k ∈ K, p k = 1 → k = 1) :
    ∃ p' : (G ⧸ K) →* (Γ ⧸ N), Double p' (QuotientGroup.mk z) ∧
      ∀ x, p' (QuotientGroup.mk x) = QuotientGroup.mk (p x) := by
  let q := QuotientGroup.mk' K
  let b := QuotientGroup.mk' N
  have h : K ≤ (b.comp p).ker := by
    intro k hk
    exact (QuotientGroup.eq_one_iff (p k)).mpr (hmap ▸ mem_map_of_mem p hk)
  let p' := QuotientGroup.lift K (b.comp p) h
  have he (x : G) : p' (q x) = b (p x) := rfl
  have hz : p z = 1 := (hp.fiber z).mpr (Or.inr rfl)
  have hq : Function.Surjective q := QuotientGroup.mk_surjective
  have hb : Function.Surjective b := QuotientGroup.mk_surjective
  refine ⟨p', ⟨?_, ?_, ?_, ?_, ?_⟩, he⟩
  · intro y
    obtain ⟨x, rfl⟩ := (hb.comp hp.onto) y
    exact ⟨q x, he x⟩
  · intro y
    obtain ⟨x, rfl⟩ := hq y
    change p' (q x) = 1 ↔ q x = 1 ∨ q x = q z
    constructor
    · intro h1
      rw [he] at h1
      have hpx : p x ∈ N := (QuotientGroup.eq_one_iff (p x)).mp h1
      rw [← hmap] at hpx
      obtain ⟨k, hk, hkx⟩ := mem_map.mp hpx
      have hker : p (k⁻¹ * x) = 1 := by rw [map_mul, map_inv, hkx, inv_mul_cancel]
      have heq : q (k⁻¹ * x) = q x := by
        rw [map_mul, map_inv, show q k = 1 from (QuotientGroup.eq_one_iff k).mpr hk, inv_one,
          one_mul]
      rw [← heq]
      rcases (hp.fiber _).mp hker with h' | h' <;> simp [h']
    · rintro (h' | h')
      · rw [h', map_one]
      · rw [h', he, hz, map_one]
  · intro y
    obtain ⟨x, rfl⟩ := hq y
    exact (map_mul q x z).symm.trans ((congrArg q (hp.central x)).trans (map_mul q z x))
  · exact (map_pow q z 2).symm.trans ((congrArg q hp.sq).trans (map_one q))
  · exact fun h1 => hp.ne (hinj z ((QuotientGroup.eq_one_iff z).mp h1) hz)

private theorem step (hp : Double p z) (hs : Stage n L Δ τ d) (hc : Scale n L Δ τ ρ)
    {w : G} (hw : Prescribed p d n L w) :
    ∃ (G' Γ' : Type) (_ : Group G') (_ : Group Γ') (d' : Γ' → Γ' → ℝ) (q : G →* G')
        (p' : G' →* Γ'), Stage n L Δ τ d' ∧ Double p' (q z) ∧ q w = 1 ∧
      (∀ g, d 1 (p g) ≤ L → p' (q g) ^ n = 1) ∧ (∀ g, d' 1 (p' (q g)) ≤ d 1 (p g) / 2) := by
  obtain ⟨K, hK, hkw, hm, hi⟩ := lifted_kernel hp hs hc hw
  have hN : (rel d n L).Normal := rel_normal hs.lhyp
  obtain ⟨p', hp', he⟩ := descend hp K (rel d n L) hm hi
  obtain ⟨d', hs', hl⟩ := hs.next_stage hc
  let q := QuotientGroup.mk' K
  let b := QuotientGroup.mk' (rel d n L)
  have hb (g : G) : p' (q g) = b (p g) := he g
  refine ⟨_, _, _, _, d', q, p', hs', hp', (QuotientGroup.eq_one_iff w).mpr hkw, ?_, ?_⟩
  · intro g hg
    rw [hb, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_closure
      ⟨p g, ⟨1, by rwa [mul_one]⟩, rfl⟩)
  · intro g
    rw [hb, ← map_one b]
    exact hl 1 (p g)

end Step

/-! ### The limiting kernel

Keep the kernel on the original group and the displacement measured in the base group.
Each stage cuts that displacement at least in half. Once it is at most `L`, the next
kernel contains either the `n`-th power or its product with the inverse involution.
-/

open MathlibExt.GroupTheory.BoundedBurnsideProblem

private abbrev Level (X : Type) [Group X] := (X → ℝ) × Subgroup X

private def Realizes {X : Type} [Group X] (n : ℕ) (L Δ τ : ℝ) (z : X) (a : Level X) :=
  ∃ (G Γ : Type) (_ : Group G) (_ : Group Γ) (d : Γ → Γ → ℝ) (f : X →* G) (p : G →* Γ),
    Stage n L Δ τ d ∧ Double p (f z) ∧ (∀ x, a.1 x = d 1 (p (f x))) ∧ a.2 = f.ker

private def Next {X : Type} [Group X] (n : ℕ) (L : ℝ) (z : X) (a b : Level X) :=
  a.2 ≤ b.2 ∧ (∀ x, b.1 x ≤ a.1 x / 2) ∧
    ∀ x, a.1 x ≤ L → x ^ n ∈ b.2 ∨ x ^ n * z⁻¹ ∈ b.2

section Limit

variable {X : Type} [Group X] {n : ℕ} {L Δ τ ρ : ℝ} {z : X}

private theorem advance (hc : Scale n L Δ τ ρ) (a : Level X) (ha : Realizes n L Δ τ z a) :
    ∃ b, Realizes n L Δ τ z b ∧ Next n L z a b := by
  obtain ⟨G, Γ, _, _, d, f, p, hs, hp, hl, hker⟩ := ha
  have hw : Prescribed p d n L 1 := ⟨.pt 1, ⊥, trivial_cover p, one_mem _⟩
  obtain ⟨G', Γ', _, _, d', q, p', hs', hp', -, hpow, hhalf⟩ := step hp hs hc hw
  let f' := q.comp f
  refine ⟨(fun x => d' 1 (p' (f' x)), f'.ker), ⟨_, _, _, _, d', f', p', hs', hp',
    fun _ => rfl, rfl⟩, ?_, ?_, ?_⟩
  · rw [hker]
    intro x hx
    change q (f x) = 1
    rw [show f x = 1 from hx, map_one]
  · intro x
    rw [hl]
    exact hhalf (f x)
  · intro x hx
    rw [hl] at hx
    have he : p' (f' (x ^ n)) = 1 := by rw [map_pow, map_pow]; exact hpow (f x) hx
    rcases (hp'.fiber _).mp he with h | h
    · exact Or.inl h
    · right
      change f' (x ^ n * z⁻¹) = 1
      rw [map_mul, map_inv, mul_inv_eq_one]
      exact h

private theorem limit (hc : Scale n L Δ τ ρ) (a : Level X) (ha : Realizes n L Δ τ z a) :
    ∃ U : Subgroup X, U.Normal ∧ z ∉ U ∧ a.2 ≤ U ∧ ∀ x, x ^ n ∈ U ∨ x ^ n * z⁻¹ ∈ U := by
  obtain ⟨f, h0, h⟩ := exists_seq (Realizes n L Δ τ z) (Next n L z) a ha (advance hc)
  let K := fun i => (f i).2
  have hm : Monotone K := monotone_nat_of_le_succ fun i => (h i).2.1
  have hk (i : ℕ) : (K i).Normal ∧ z ∉ K i := by
    obtain ⟨_, _, _, _, _, g, _, -, hp, -, he⟩ := (h i).1
    unfold K
    rw [he]
    exact ⟨inferInstance, hp.ne⟩
  have _ : ∀ i, (K i).Normal := fun i => (hk i).1
  refine ⟨⨆ i, K i, iSup_normal K, ?_, ?_, ?_⟩
  · intro hz
    obtain ⟨i, hi⟩ := (mem_iSup_of_directed hm.directed_le).mp hz
    exact (hk i).2 hi
  · rw [← h0]; exact le_iSup K 0
  · intro x
    have hl : 0 < L := by linarith [hc.L_ge]
    have decay (i : ℕ) : (f i).1 x ≤ a.1 x / 2 ^ i := by
      induction i with
      | zero => simp [h0]
      | succ i ih =>
        apply ((h i).2.2.1 x).trans
        rw [pow_succ, div_mul_eq_div_div]
        exact div_le_div_of_nonneg_right ih (by norm_num)
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (a.1 x / L) (show (1 : ℝ) < 2 by norm_num)
    have hsmall : (f i).1 x ≤ L := by
      refine (decay i).trans ((div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ i)).mpr ?_)
      rw [div_lt_iff₀ hl] at hi
      linarith
    exact ((h i).2.2.2 x hsmall).imp (fun hx => le_iSup K (i + 1) hx)
      (fun hx => le_iSup K (i + 1) hx)

private theorem starts {Γ : Type} [Group Γ] {p : X →* Γ} {d : Γ → Γ → ℝ}
    (hp : Double p z) (hs : Stage n L Δ τ d) (hc : Scale n L Δ τ ρ)
    {w : X} (hw : Prescribed p d n L w) :
    ∃ U : Subgroup X, U.Normal ∧ z ∉ U ∧ w ∈ U ∧ ∀ x, x ^ n ∈ U ∨ x ^ n * z⁻¹ ∈ U := by
  obtain ⟨_, _, _, _, d', q, p', hs', hp', hw', -⟩ := step hp hs hc hw
  obtain ⟨U, hu, hz, hle, hpow⟩ := limit hc (z := z) (fun x => d' 1 (p' (q x)), q.ker)
    ⟨_, _, _, _, d', q, p', hs', hp', fun _ => rfl, rfl⟩
  exact ⟨U, hu, hz, hle hw', hpow⟩

end Limit

/-! ### Prescribing the first rotation

The commutator of the generators is not a square, so its exponent in its cyclic class
is odd. Twisting the lifted generator by the nontrivial unit of the integers therefore
twists the `n`-th power of the commutator as well.
-/

open scoped commutatorElement

private def u : F := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆

private theorem not_square : ¬IsSquare u := by
  rintro ⟨v, hv⟩
  have h₂ : v ^ 2 = u := by rw [sq, ← hv]
  have h₄ : v ^ 4 = u ^ 2 := by rw [← h₂, ← pow_mul]
  have hu : FreeGroup.norm u = 4 := by decide
  have hu' : FreeGroup.norm (u ^ 2) = 8 := by decide
  have a := FreeGroup.norm_pow_succ v 1
  have b := FreeGroup.norm_pow_succ v 3
  rw [show 1 + 1 = (2 : ℕ) by rfl, h₂, hu] at a
  rw [show 3 + 1 = (4 : ℕ) by rfl, h₄, hu'] at b
  have hn : FreeGroup.norm v = 2 := by omega
  have h := FreeGroup.toWord_mul_sublist v v
  rw [← hv] at h
  change u.toWord.length = 4 at hu
  change v.toWord.length = 2 at hn
  have he := h.eq_of_length_le (by rw [List.length_append, hn, hu])
  have hd : u.toWord[0]? ≠ u.toWord[2]? := by decide
  apply hd
  rw [he, List.getElem?_append_left (by omega : 0 < v.toWord.length),
    List.getElem?_append_right (by omega : v.toWord.length ≤ 2), hn]

private theorem short_u {n : ℕ} {L Δ τ : ℝ} (hc : Const n L Δ τ) :
    IsClass wd n L (centralizer {u}) := by
  let P := Group.Generators.mk FreeGroup.of (FreeGroup.closure_range_of (Fin 2))
  have hlen : P.wordLength u ≤ 4 := by
    refine (P.wordLength_le_iff _).mpr ⟨[(0, true), (1, true), (0, false), (1, false)],
      le_rfl, ?_⟩
    simp [P, Group.Generators.wordProd, u, commutatorElement_def, mul_assoc]
  have hne : u ≠ 1 := fun h => not_square (h.symm ▸ IsSquare.one)
  refine ⟨u, 1, ?_, ?_, rfl⟩
  · rw [wd, mul_one, inv_one, one_mul]
    have hl : (P.wordLength u : ℝ) ≤ 4 := by exact_mod_cast hlen
    exact hl.trans (by linarith [hc.L_ge])
  · intro he
    have h := le_wordLength_pow hne n
    rw [he, Group.Generators.wordLength_one] at h
    exact hc.odd.pos.not_ge h

private abbrev Start := F × ℤˣ
private def z₀ : Start := (1, -1)
private def proj : Start →* F := MonoidHom.fst _ _

private theorem initial : Double proj z₀ where
  onto x := ⟨(x, 1), rfl⟩
  fiber := by
    rintro ⟨x, y⟩
    change x = 1 ↔ (x, y) = (1, 1) ∨ (x, y) = (1, -1)
    rw [Prod.mk.injEq, Prod.mk.injEq, ← and_or_left, and_iff_left (Int.units_eq_one_or y)]
  central := by
    rintro ⟨x, y⟩
    exact Prod.ext ((mul_one x).trans (one_mul x).symm) (mul_comm y (-1))
  sq := Prod.ext (one_pow _) (Int.units_sq _)
  ne h := (by decide : (-1 : ℤˣ) ≠ 1) (congrArg Prod.snd h)

private theorem first_lift {n : ℕ} {L Δ τ : ℝ} (hs : Stage n L Δ τ wd) (hc : Const n L Δ τ) :
    Prescribed proj wd n L (u ^ n, -1) := by
  have he := short_u hc
  obtain ⟨x, hx, hi⟩ := hs.class_zpowers hc he
  have hu : u ∈ centralizer {u} := mem_centralizer_singleton_iff.mpr (Commute.refl u)
  rw [hx] at hu
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hu
  have hodd : Odd k := Int.not_even_iff_odd.mp fun h => not_square (hk ▸ h.isSquare_zpow x)
  let t : Start := (x ^ n, -1)
  refine ⟨.cl ⟨_, he⟩, zpowers t, power_cover hs hc he hx hi (show proj t = x ^ n from rfl),
    mem_zpowers_iff.mpr ⟨k, ?_⟩⟩
  apply Prod.ext
  · change (x ^ n) ^ k = u ^ n
    rw [← zpow_natCast x, zpow_comm, hk, zpow_natCast]
  · exact hodd.neg_one_zpow

/-! ### A central involution in the derived subgroup -/

private theorem example_group : ∃ (G : Type) (_ : Group G) (n : ℕ) (z a b : G),
    Odd n ∧ z ∈ center G ∧ z ≠ 1 ∧ z ^ 2 = 1 ∧ ⁅a, b⁆ ^ n = z ∧
    ∀ g : G, g ^ n = 1 ∨ g ^ n = z := by
  obtain ⟨n, L, Δ, τ, ρ, hc, hτ⟩ := exists_scale
  have hs := stage_zero hc.toConst hτ
  obtain ⟨U, hU, hz, hw, hpow⟩ := starts initial hs hc (first_lift hs hc.toConst)
  let q := QuotientGroup.mk' U
  let f := q.comp (MonoidHom.inl F ℤˣ)
  have hq : Function.Surjective q := QuotientGroup.mk_surjective
  refine ⟨Start ⧸ U, _, n, q z₀, f (FreeGroup.of 0), f (FreeGroup.of 1), hc.odd, ?_,
    fun h => hz ((QuotientGroup.eq_one_iff _).mp h), ?_, ?_, ?_⟩
  · rw [mem_center_iff]
    intro y
    obtain ⟨x, rfl⟩ := hq y
    rw [← map_mul, ← map_mul, initial.central]
  · rw [← map_pow, initial.sq, map_one]
  · rw [← map_commutatorElement, ← map_pow]
    change q (u ^ n, 1) = q z₀
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa [z₀, Prod.div_def] using hw
  · intro y
    obtain ⟨x, rfl⟩ := hq y
    rw [← map_pow]
    rcases hpow x with h | h
    · exact Or.inl ((QuotientGroup.eq_one_iff _).mpr h)
    · exact Or.inr (QuotientGroup.eq_iff_div_mem.mpr (by rwa [div_eq_mul_inv]))

@[expose] public section

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.13 (S. G.
Ivanov). UnsolvedMath record UM-00700090 (`KOU-2.13`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`π` is any set of primes (a `Set ℕ`; its non-primes play no role) and `π'` the primes outside `π`; a
`π`-element is an element of finite order whose prime divisors lie in `π`. The direct decomposition
is internal: `P ⊓ Q = ⊥`, `P ⊔ Q = ⊤` and `P`, `Q` commute elementwise.
-/

/-- `g` is a `π`-element for a set `π` of primes: `g` has finite order and every prime divisor of
its order lies in `π`. -/
def IsPiElement (π : Set ℕ) {G : Type*} [Group G] (g : G) : Prop :=
  0 < orderOf g ∧ ∀ p : ℕ, p.Prime → p ∣ orderOf g → p ∈ π

/-- `H` is a maximal `π`-subgroup: all its elements are `π`-elements and no larger subgroup has this
property. -/
def IsMaximalPiSubgroup (π : Set ℕ) {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  (∀ g ∈ H, IsPiElement π g) ∧ ∀ K : Subgroup G, (∀ g ∈ K, IsPiElement π g) → H ≤ K → K = H

/-- Kourovka 2.13 (S. G. Ivanov): for every set `π` of primes, a periodic group `G` in which every
`π`-element commutes with every `π'`-element is the (internal) direct product of a maximal
`π`-subgroup and a maximal `π'`-subgroup (`π'` = the primes outside `π`). -/
def piPiPrimeDirectDecomposition : Prop :=
  ∀ (π : Set ℕ) (G : Type) [Group G], IsMulTorsion G →
    (∀ x y : G, IsPiElement π x → IsPiElement πᶜ y → x * y = y * x) →
    ∃ P Q : Subgroup G, IsMaximalPiSubgroup π P ∧ IsMaximalPiSubgroup πᶜ Q ∧ P ⊓ Q = ⊥ ∧
      P ⊔ Q = ⊤ ∧ ∀ x ∈ P, ∀ y ∈ Q, x * y = y * x

/-- **Periodic groups without a π × π' decomposition.** For some set of primes `π` there is a
periodic group in which the `π`-elements commute with the `π'`-elements, but which is not an
internal direct product of a maximal `π`-subgroup and a maximal `π'`-subgroup. Here `π'` consists
of the primes outside `π`.

Source: E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49
(2026), Archive of Solved Problems, Problem 2.13 (S. G. Ivanov); resolution: Yu. I. Merzlyakov
(1973), using S. I. Adian, On some torsion-free groups, Math. USSR-Izv. 5 (1971), 475-484, Kourovka
Archive, Problem 2.13.
-/
public theorem piPiPrimeDirectDecomposition_refuted : ¬ piPiPrimeDirectDecomposition := by
  intro h
  obtain ⟨G, _, n, z, a, b, hn, hz, hne, hs, he, hpow⟩ := example_group
  have hexp (x : G) : x ^ (2 * n) = 1 := by
    rw [mul_comm, pow_mul]
    rcases hpow x with hx | hx
    · rw [hx, one_pow]
    · rw [hx, hs]
  have ht : IsMulTorsion G := fun x => isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2 * n, Nat.mul_pos (by decide) hn.pos, hexp x⟩
  have hcentral (x : G) (hx : IsPiElement {2} x) : x ∈ center G := by
    have hc : Nat.Coprime (orderOf x) n := by
      apply Nat.coprime_of_dvd
      intro k hk hd
      have h2 : k = 2 := hx.2 k hk hd
      rw [h2]
      exact hn.not_two_dvd_nat
    have h2 : x ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (hc.dvd_mul_right.mp (orderOf_dvd_iff_pow_eq_one.mpr (hexp x)))
    have hx' : x ^ n = x := by
      obtain ⟨k, rfl⟩ := hn
      rw [pow_succ, pow_mul, h2, one_pow, one_mul]
    rcases hpow x with hh | hh <;> rw [← hx', hh]
    · exact one_mem _
    · exact hz
  obtain ⟨P, Q, hp, hq, -, htop, -⟩ := h {2} G ht
    (fun x y hx _ => (mem_center_iff.mp (hcentral x hx) y).symm)
  have hP : P ≤ center G := fun x hx => hcentral x (hp.1 x hx)
  have hall : Q ⊔ center G = ⊤ :=
    top_unique (htop.ge.trans (sup_le (hP.trans le_sup_right) le_sup_left))
  have hQ : Q.Normal := normalizer_eq_top_iff.mp (top_unique
    (hall.ge.trans (sup_le le_normalizer (center_le_normalizer _))))
  have hder := hQ.commutator_le_of_self_sup_commutative_eq_top hall
  have hm : z ∈ Q := by
    rw [← he]
    exact pow_mem (hder (commutator_mem_commutator (mem_top a) (mem_top b))) _
  have ho : orderOf z = 2 := orderOf_eq_prime hs hne
  exact (hq.1 z hm).2 2 Nat.prime_two (by rw [ho]) (Set.mem_singleton 2)

end

end MathlibExt.GroupTheory.PiPiPrimeDirectDecompositionKourovka2Problem13Wanted
