/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.StableLineMaps
import MathlibExt.AlgebraicGeometry.CoherentEuler.Cohomology
import MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
import MathlibExt.AlgebraicGeometry.FlatDirectImageSections
import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.PullbackSections
import MathlibExt.AlgebraicGeometry.NativeTensorComparisons
import MathlibExt.AlgebraicGeometry.SchemeModulesEpi

/-!
# The tangent sheaf of degree-one stable lines

For a family `(π : C → T, f : C → ℙʳ)` of one-pointed genus-zero stable maps of degree one over a
Noetherian complex scheme `T`, the direct image under `π` of the pullback of the tangent sheaf of
`ℙʳ`, taken as the cokernel of the Euler map, is locally free of rank `2r + 1`. The families and the
sheaves are those of `MathlibExt.AlgebraicGeometry.StableLineMaps`.

## Main results

* `WantedExt.AlgebraicGeometry.StableLineMapComparisonWanted.relative_map_tangent_bundle`

The hypotheses `0 < r` and stability of the maps are part of the statement but are not used.
-/

open MathlibExt.AlgebraicGeometry.LineSectionScalars (fromTop)
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

namespace MathlibExt.AlgebraicGeometry.StableLineMaps

section EulerSequence

variable {Y : Scheme.{u}} {L P E : Y.Modules} {κ : Type}
  (S : κ → Γ(L, ⊤)) (ε : structureModule Y ⟶ P) (q : P ⟶ E) (pr : κ → (P ⟶ L))

private theorem frame_eq_zero {s : Γ(L, ⊤)} {W : Y.Opens} (h : W ≤ frameLocus s) (a : Γ(Y, W))
    (ha : a • restr L (le_top : W ≤ ⊤) s = 0) : a = 0 :=
  (isFrameOn_frameLocus s).eq_of_smul_res_eq h (by rw [ha, zero_smul])

variable (hS : IsFrameCover S) (hε : ∀ (k : κ) (U : Y.Opens) (a : Γ(Y, U)),
    (pr k).app U (appO ε U a) = a • restr L (le_top : U ≤ ⊤) (S k))

include hS hε in
private theorem appO_injective (U : Y.Opens) : Function.Injective (appO ε U) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : ∀ k, a • restr L (le_top : U ≤ ⊤) (S k) = 0 := fun k => by rw [← hε, ha, map_zero]
  refine eq_of_resO_eq (fun k => frameLocus (S k) ⊓ U) U (fun k => inf_le_right) (fun y hy => ?_)
    fun k => ?_
  · obtain ⟨k, hk⟩ := hS y
    exact Opens.mem_iSup.2 ⟨k, hk, hy⟩
  · rw [map_zero]
    refine frame_eq_zero (s := S k) inf_le_left _ ?_
    have h2 := congrArg (restr L (inf_le_right : frameLocus (S k) ⊓ U ≤ U)) (h1 k)
    rwa [restr_smul, restr_restr, map_zero] at h2

variable (hq0 : ∀ (U : Y.Opens) (a : Γ(Y, U)), q.app U (appO ε U a) = 0)
  (hq : ∀ (U : Y.Opens) (x : Γ(P, U)), q.app U x = 0 → ∃ a, appO ε U a = x)
  (hqs : ∀ (U : Y.Opens) (z : Γ(E, U)), ∀ y ∈ U, ∃ (V : Y.Opens) (h : V ≤ U), y ∈ V ∧
    ∃ p : Γ(P, V), q.app V p = restr E h z)

include hε hq0 hq hqs in
/-- Every section of `E` on an open where `S k` is a frame lifts to a section of `P`. -/
private theorem lift_frame (k : κ) {W : Y.Opens} (hW : W ≤ frameLocus (S k)) (z : Γ(E, W)) :
    ∃ p : Γ(P, W), q.app W p = z := by
  have h1 : ∀ y : {y : Y // y ∈ W}, ∃ (V : Y.Opens) (h : V ≤ W), y.1 ∈ V ∧
      ∃ p : Γ(P, V), q.app V p = restr E h z ∧ (pr k).app V p = 0 := by
    intro y
    obtain ⟨V, hVW, hyV, p, hp⟩ := hqs W z y.1 y.2
    obtain ⟨c, hc⟩ := (isFrameOn_frameLocus (S k)).exists_smul_res_eq (hVW.trans hW)
      ((pr k).app V p)
    refine ⟨V, hVW, hyV, p - appO ε V c, ?_, ?_⟩
    · rw [map_sub, hq0, sub_zero, hp]
    · rw [map_sub, hε, sub_eq_zero]
      exact hc.symm
  choose V hVW hyV p hp hp0 using h1
  have hcov : W ≤ ⨆ y, V y := fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩
  obtain ⟨t, ht⟩ := P.exists_restr_eq V hVW hcov p (fun y y' => by
    rw [← sub_eq_zero]
    obtain ⟨a, ha⟩ := hq _ (restr P (inf_le_left : V y ⊓ V y' ≤ V y) (p y) -
      restr P (inf_le_right : V y ⊓ V y' ≤ V y') (p y')) (by
        rw [map_sub, app_restr, app_restr, hp, hp, restr_restr, restr_restr, sub_self])
    have h2 : a = 0 := by
      refine frame_eq_zero (s := S k) (inf_le_left.trans ((hVW y).trans hW)) _ ?_
      rw [← hε, ha, map_sub, app_restr, app_restr, hp0, hp0, map_zero, map_zero, sub_zero]
    rw [← ha, h2, map_zero])
  refine ⟨t, E.eq_of_restr_eq V hcov hVW fun y => ?_⟩
  rw [← app_restr, ht, hp]

include hS hε hq0 hq hqs in
/-- Lifting over an open where the Čech cohomology of the structure sheaf vanishes. -/
private theorem lift_open {ι : Type u} {U : Y.Opens} (W : ι → Y.Opens) (hW : ∀ a, W a ≤ U)
    (hcov : U ≤ ⨆ a, W a) (l : ι → κ) (hl : ∀ a, W a ≤ frameLocus (S (l a)))
    (hcech : ∀ c : ∀ a b, Γ(Y, W a ⊓ W b),
      (∀ a b e, resO (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        (W a ⊓ W b) ⊓ W e ≤ W b ⊓ W e) (c b e) -
      resO (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        (W a ⊓ W b) ⊓ W e ≤ W a ⊓ W e) (c a e) + resO inf_le_left (c a b) = 0) →
      ∃ t : ∀ a, Γ(Y, W a), ∀ a b, c a b =
        resO (inf_le_right : W a ⊓ W b ≤ W b) (t b) - resO (inf_le_left : W a ⊓ W b ≤ W a) (t a))
    (z : Γ(E, U)) : ∃ p : Γ(P, U), q.app U p = z := by
  choose p hp using fun a => lift_frame S ε q pr hε hq0 hq hqs (l a) (hl a) (restr E (hW a) z)
  choose c hc using fun a b => hq (W a ⊓ W b) (restr P (inf_le_right : W a ⊓ W b ≤ W b) (p b) -
    restr P (inf_le_left : W a ⊓ W b ≤ W a) (p a)) (by
      rw [map_sub, app_restr, app_restr, hp, hp, restr_restr, restr_restr, sub_self])
  obtain ⟨t, ht⟩ := hcech c (fun a b e => by
    apply appO_injective S ε pr hS hε
    rw [map_add, map_sub, appO_resO, appO_resO, appO_resO, hc, hc, hc, map_sub, map_sub, map_sub,
      restr_restr, restr_restr,
      restr_restr, restr_restr, restr_restr, restr_restr, map_zero]
    abel)
  obtain ⟨x, hx⟩ := P.exists_restr_eq W hW hcov (fun a => p a - appO ε (W a) (t a)) (fun a b => by
    have h1 := hc a b
    rw [ht, map_sub, appO_resO, appO_resO] at h1
    rw [map_sub, map_sub, sub_eq_sub_iff_sub_eq_sub]
    rw [← neg_sub, ← neg_sub (restr P _ (appO ε (W b) (t b)))]
    rw [h1])
  refine ⟨x, E.eq_of_restr_eq W hcov hW fun a => ?_⟩
  rw [← app_restr, hx, map_sub, hq0, sub_zero, hp]

end EulerSequence

section Basis

variable {Y : Scheme.{u}} {L P E : Y.Modules} {κ : Type} [Fintype κ] [DecidableEq κ]
  (S : κ → Γ(L, ⊤)) (ε : structureModule Y ⟶ P) (q : P ⟶ E) (pr : κ → (P ⟶ L)) (inj : κ → (L ⟶ P))

/-- Candidate basis sections of the quotient; `bas_bijective` gives the basis criterion. -/
private noncomputable def bas (i i' : κ) : {k // k ≠ i} ⊕ κ → Γ(E, ⊤) :=
  Sum.elim (fun k => q.app ⊤ ((inj k).app ⊤ (S i))) (fun k => q.app ⊤ ((inj k).app ⊤ (S i')))

private theorem bas_bijective (hε : ∀ (k : κ) (U : Y.Opens) (a : Γ(Y, U)),
      (pr k).app U (appO ε U a) = a • restr L (le_top : U ≤ ⊤) (S k))
    (hq0 : ∀ (U : Y.Opens) (a : Γ(Y, U)), q.app U (appO ε U a) = 0)
    (hq : ∀ (U : Y.Opens) (x : Γ(P, U)), q.app U x = 0 → ∃ a, appO ε U a = x)
    (hpi : ∀ (U : Y.Opens) (x : Γ(P, U)), ∑ k, (inj k).app U ((pr k).app U x) = x)
    (hip : ∀ (k k' : κ) (U : Y.Opens) (m : Γ(L, U)),
      (pr k').app U ((inj k).app U m) = if k = k' then m else 0)
    {A : Type u} [CommRing A] {U : Y.Opens} (τ : A →+* Γ(Y, U)) (hτ : Function.Surjective τ)
    (i i' : κ) (hL : Function.Bijective (fun v : Fin 2 → A =>
      ∑ l, τ (v l) • restr L (le_top : U ≤ ⊤) (![S i, S i'] l)))
    (hsurj : ∀ z : Γ(E, U), ∃ p, q.app U p = z) :
    Function.Bijective (fun v : {k // k ≠ i} ⊕ κ → A =>
      ∑ j, τ (v j) • restr E (le_top : U ≤ ⊤) (bas S q inj i i' j)) := by
  let s := restr L (le_top : U ≤ ⊤) (S i)
  let s' := restr L (le_top : U ≤ ⊤) (S i')
  have hL1 : ∀ m : Γ(L, U), ∃ a b : A, τ a • s + τ b • s' = m := by
    intro m
    obtain ⟨v, hv⟩ := hL.2 m
    simp only [Fin.sum_univ_two] at hv
    exact ⟨v 0, v 1, hv⟩
  have hL2 : ∀ a b a' b' : A, τ a • s + τ b • s' = τ a' • s + τ b' • s' → a = a' ∧ b = b' := by
    intro a b a' b' h
    have h1 := hL.1 (a₁ := ![a, b]) (a₂ := ![a', b']) (by
      simp only [Fin.sum_univ_two]
      exact h)
    exact ⟨congrFun h1 0, congrFun h1 1⟩
  choose a b hab using fun k => hL1 (restr L (le_top : U ≤ ⊤) (S k))
  obtain ⟨hai, hbi⟩ : a i = 1 ∧ b i = 0 := hL2 _ _ _ _ (by
    rw [hab, map_one, one_smul, map_zero, zero_smul, add_zero])
  let Φ : (κ → A) → (κ → A) → Γ(P, U) := fun α β =>
    ∑ k, (inj k).app U (τ (α k) • s + τ (β k) • s')
  have hΦ : ∀ α β k, (pr k).app U (Φ α β) = τ (α k) • s + τ (β k) • s' := by
    intro α β k
    change (pr k).app U (∑ k', _) = _
    rw [map_sum]
    simp only [hip]
    rw [Finset.sum_ite_eq' Finset.univ k]
    simp
  have hPext : ∀ x y : Γ(P, U), (∀ k, (pr k).app U x = (pr k).app U y) → x = y := by
    intro x y h
    rw [← hpi U x, ← hpi U y]
    exact Finset.sum_congr rfl fun k _ => by rw [h]
  -- the coordinates extended by zero
  let α : ({k // k ≠ i} ⊕ κ → A) → κ → A := fun v k => if h : k ≠ i then v (Sum.inl ⟨k, h⟩) else 0
  let G : ({k // k ≠ i} ⊕ κ → A) → Γ(E, U) := fun v =>
    ∑ j, τ (v j) • restr E (le_top : U ≤ ⊤) (bas S q inj i i' j)
  have hG : ∀ v, G v = q.app U (Φ (α v) (fun k => v (Sum.inr k))) := by
    intro v
    have h1 : ∀ (k : κ) (m : Γ(L, ⊤)), restr E (le_top : U ≤ ⊤) (q.app ⊤ ((inj k).app ⊤ m)) =
        q.app U ((inj k).app U (restr L le_top m)) := fun k m => by rw [app_restr, app_restr]
    change (∑ j, _) = q.app U (∑ k, _)
    rw [Fintype.sum_sum_type, map_sum]
    simp only [map_add, Finset.sum_add_distrib]
    congr 1
    · rw [← Fintype.sum_subtype_add_sum_subtype (fun k : κ => k ≠ i)
        (fun k => q.app U ((inj k).app U (τ (α v k) • s)))]
      have h2 : ∑ k : {k : κ // ¬ k ≠ i}, q.app U ((inj k.1).app U (τ (α v k.1) • s)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have h3 : α v k.1 = 0 := dite_eq_right k.2
        rw [h3, map_zero, zero_smul, map_zero, map_zero]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h3 : α v k.1 = v (Sum.inl k) := dite_eq_left k.2
      rw [h3, Hom.app_smul, Hom.app_smul, ← h1]
      rfl
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Hom.app_smul, Hom.app_smul, ← h1]
      rfl
  have hSk : ∀ (c : A) (k : κ), τ c • restr L (le_top : U ≤ ⊤) (S k) =
      τ (c * a k) • s + τ (c * b k) • s' := by
    intro c k
    rw [← hab, smul_add, smul_smul, smul_smul, map_mul, map_mul]
  constructor
  · -- injectivity
    have hsub : ∀ v w, G (v - w) = G v - G w := by
      intro v w
      change (∑ j, τ (v j - w j) • _) = (∑ j, _) - ∑ j, _
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_sub, sub_smul]
    have hker : ∀ v, G v = 0 → v = 0 := by
      intro v hv
      rw [hG] at hv
      obtain ⟨d, hd⟩ := hq _ _ hv
      obtain ⟨c, rfl⟩ := hτ d
      have h1 : ∀ k, α v k = c * a k ∧ v (Sum.inr k) = c * b k := by
        intro k
        have h2 := congrArg ((pr k).app U) hd
        rw [hε, hΦ, hSk] at h2
        obtain ⟨h3, h4⟩ := hL2 _ _ _ _ h2
        exact ⟨h3.symm, h4.symm⟩
      have hc : c = 0 := by
        have h2 := (h1 i).1
        rw [hai, mul_one] at h2
        rw [← h2]
        exact dite_eq_right (not_not.2 rfl)
      funext j
      rcases j with k | k
      · have h2 := (h1 k.1).1
        rw [hc, zero_mul] at h2
        have h3 : α v k.1 = v (Sum.inl k) := dite_eq_left k.2
        rw [← h3, h2]; rfl
      · rw [(h1 k).2, hc, zero_mul]; rfl
    intro v w hvw
    exact sub_eq_zero.1 (hker _ (by rw [hsub]; exact sub_eq_zero.2 hvw))
  · -- surjectivity
    intro z
    obtain ⟨p, hp⟩ := hsurj z
    choose α₀ β₀ hαβ using fun k => hL1 ((pr k).app U p)
    let c := α₀ i
    let v : {k // k ≠ i} ⊕ κ → A :=
      Sum.elim (fun k => α₀ k.1 - c * a k.1) (fun k => β₀ k - c * b k)
    refine ⟨v, ?_⟩
    change G v = z
    have h1 : Φ (α v) (fun k => v (Sum.inr k)) = p - appO ε U (τ c) := by
      refine hPext _ _ fun k => ?_
      rw [hΦ, map_sub, hε, hSk c k, ← hαβ]
      have h2 : α v k = α₀ k - c * a k := by
        by_cases hk : k = i
        · subst hk
          rw [hai, mul_one, sub_self]
          exact dite_eq_right (not_not.2 rfl)
        · exact dite_eq_left hk
      have h3 : v (Sum.inr k) = β₀ k - c * b k := rfl
      rw [h2, h3, map_sub, map_sub, sub_smul, sub_smul]
      abel
    rw [hG, h1, map_sub, hq0, sub_zero, hp]

end Basis

private theorem sum_app {Y : Scheme.{u}} {M N : Y.Modules} {A : Type*} (s : Finset A)
    (φ : A → (M ⟶ N)) (O : Y.Opens) (x : Γ(M, O)) :
    (∑ a ∈ s, φ a).app O x = ∑ a ∈ s, (φ a).app O x := by
  let ev : (M ⟶ N) →+ Γ(N, O) := AddMonoidHom.mk' (fun t => t.app O x) fun _ _ => rfl
  exact map_sum ev φ s

section Trivialization

variable {T : Scheme.{u}} {M : T.Modules} {κ : Type} [Fintype κ] (w : κ → Γ(M, ⊤))

/-- the linear combinations of global sections over an open -/
private noncomputable def comb (V : T.Opens) (v : κ → Γ(T, V)) : Γ(M, V) :=
  ∑ j, v j • restr M (le_top : V ≤ ⊤) (w j)

private theorem res_comb {V V' : T.Opens} (h : V' ≤ V) (v : κ → Γ(T, V)) :
    restr M h (comb w V v) = comb w V' (fun j => resO h (v j)) := by
  rw [comb, comb, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [restr_smul, restr_restr]

private theorem comb_reindex_bijective {ι : Type} [Fintype ι] (e : κ ≃ ι) {V : T.Opens}
    (h : Function.Bijective (comb w V)) : Function.Bijective (comb (w ∘ e.symm) V) := by
  have h1 : comb (w ∘ e.symm) V = comb w V ∘ (e.arrowCongr (Equiv.refl _)).symm := by
    funext v
    rw [comb, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [h1]
  exact h.comp (Equiv.bijective _)

/-- Sections which form a basis over small affine opens form a basis over all small opens. -/
private theorem comb_bijective_of_le {N : T.Opens}
    (h : ∀ V : T.Opens, IsAffineOpen V → V ≤ N → Function.Bijective (comb w V)) :
    ∀ V : T.Opens, V ≤ N → Function.Bijective (comb w V) := by
  have hcov : ∀ V : T.Opens, V ≤ ⨆ U : {U : T.Opens // IsAffineOpen U ∧ U ≤ V}, U.1 := by
    intro V x hx
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := V) (x := x) hx
    exact Opens.mem_iSup.2 ⟨⟨U, hU, hUV⟩, hxU⟩
  have hinj : ∀ V : T.Opens, V ≤ N → Function.Injective (comb w V) := by
    intro V hV v v' hvv
    funext j
    refine eq_of_resO_eq (fun U : {U : T.Opens // IsAffineOpen U ∧ U ≤ V} => U.1) V
      (fun U => U.2.2) (hcov V) fun U => ?_
    have h1 := congrArg (restr M U.2.2) hvv
    rw [res_comb, res_comb] at h1
    exact congrFun ((h U.1 U.2.1 (U.2.2.trans hV)).1 h1) j
  intro V hV
  refine ⟨hinj V hV, fun m => ?_⟩
  choose v hv using fun U : {U : T.Opens // IsAffineOpen U ∧ U ≤ V} =>
    (h U.1 U.2.1 (U.2.2.trans hV)).2 (restr M U.2.2 m)
  have h1 : ∀ j, ∃ t : Γ(T, V), ∀ U : {U : T.Opens // IsAffineOpen U ∧ U ≤ V},
      resO U.2.2 t = v U j := by
    intro j
    refine (structureModule T).exists_restr_eq
      (fun U : {U : T.Opens // IsAffineOpen U ∧ U ≤ V} => U.1)
      (fun U => U.2.2) (hcov V) (fun U => v U j) fun U U' => ?_
    have h2 := congrArg (restr M (inf_le_left : U.1 ⊓ U'.1 ≤ U.1)) (hv U)
    have h3 := congrArg (restr M (inf_le_right : U.1 ⊓ U'.1 ≤ U'.1)) (hv U')
    rw [res_comb, restr_restr] at h2 h3
    exact congrFun (hinj _ (inf_le_left.trans (U.2.2.trans hV)) (h2.trans h3.symm)) j
  choose t ht using h1
  refine ⟨t, M.eq_of_restr_eq (fun U : {U : T.Opens // IsAffineOpen U ∧ U ≤ V} => U.1)
    (hcov V) (fun U => U.2.2) fun U => ?_⟩
  rw [res_comb, ← hv]
  exact congrArg (comb w U.1) (funext fun j => ht j U)

/-- Global sections which form a basis over small affine opens trivialise the module. -/
private theorem nonempty_iso {N : T.Opens}
    (h : ∀ V : T.Opens, IsAffineOpen V → V ≤ N → Function.Bijective (comb w V)) :
    Nonempty ((Scheme.Modules.pullback N.ι).obj M ≅ ∐ fun _ : κ => structureModule N.toScheme) := by
  classical
  have h1 := comb_bijective_of_le w h
  have : HasFiniteBiproducts T.Modules := Abelian.hasFiniteBiproducts
  let Ψ : (⨁ fun _ : κ => structureModule T) ⟶ M := biproduct.desc fun j => fromTop M (w j)
  have hΨ : ∀ V : T.Opens, V ≤ N → Function.Bijective (Ψ.app V) := by
    intro V hV
    let θ : Γ(⨁ fun _ : κ => structureModule T, V) → κ → Γ(T, V) := fun x j =>
      (biproduct.π (fun _ : κ => structureModule T) j).app V x
    have hθ : Function.Bijective θ := by
      refine Function.bijective_iff_has_inverse.2 ⟨fun v => ∑ j,
        appO (biproduct.ι (fun _ : κ => structureModule T) j) V (v j), fun x => ?_, fun v => ?_⟩
      · have h2 := biproduct.total (f := fun _ : κ => structureModule T)
        have h3 := congrArg (fun φ : (⨁ fun _ : κ => structureModule T) ⟶
          (⨁ fun _ : κ => structureModule T) => φ.app V x) h2
        dsimp only at h3
        rw [sum_app] at h3
        exact h3
      · funext j
        change (biproduct.π (fun _ : κ => structureModule T) j).app V (∑ j', _) = _
        rw [map_sum, Finset.sum_eq_single j]
        · have h2 := biproduct.ι_π_self (fun _ : κ => structureModule T) j
          exact congrArg (fun φ : structureModule T ⟶ structureModule T => appO φ V (v j)) h2
        · intro j' _ hj
          have h2 := biproduct.ι_π_ne (fun _ : κ => structureModule T) hj
          exact congrArg (fun φ : structureModule T ⟶ structureModule T => appO φ V (v j')) h2
        · exact fun h => absurd (Finset.mem_univ j) h
    have h2 : ⇑(Ψ.app V) = comb w V ∘ θ := by
      funext x
      have h3 : Ψ = ∑ j, biproduct.π (fun _ : κ => structureModule T) j ≫ fromTop M (w j) :=
        biproduct.desc_eq
      rw [h3, sum_app]
      rfl
    rw [h2]
    exact (h1 V hV).comp hθ
  have h3 : IsIso ((Scheme.Modules.pullback N.ι).map Ψ) := isIsoOn_iff_isIso_pullback.mp hΨ
  let e₁ := asIso ((Scheme.Modules.pullback N.ι).map Ψ)
  let e₂ : (∐ fun _ : κ => structureModule T) ≅ ⨁ fun _ : κ => structureModule T :=
    (biproduct.isoCoproduct _).symm
  let e₃ := PreservesCoproduct.iso (Scheme.Modules.pullback N.ι) (fun _ : κ => structureModule T)
  exact ⟨(e₁.symm ≪≫ (Scheme.Modules.pullback N.ι).mapIso e₂.symm ≪≫ e₃) ≪≫
    Limits.Sigma.mapIso fun _ => pullbackStructureModuleIso N.ι⟩

end Trivialization

open AlgebraicBundleGeometry PerverseSheaves

section CoordinateSections

variable {r : ℕ} (X : ProjectiveBundle Point 0 r (targetGenerators r))

/-- The coordinate sections of the tautological quotient. -/
private noncomputable def targetSection (i : Fin (r + 1)) : Γ(X.tautological, ⊤) :=
  appO (targetCoordinate (X := X) i) ⊤ (1 : Γ(X.total.left, ⊤))

private theorem isFrameCover_targetSection : IsFrameCover (targetSection X) := by
  refine isFrameCover_of_epi X.isLine (fun i => targetCoordinate (X := X) i) ?_
  intro Z g hg
  have h1 : X.quotient ≫ g = 0 := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction X.projection.left).homEquiv _ _).injective
    refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan
      (R := Point.left.ringCatSheaf) (Fin (r + 1))) _ _ fun i => ?_
    have h2 : (Scheme.Modules.pullback X.projection.left).map (SheafOfModules.ιFree i) ≫
        X.quotient ≫ g = 0 := by
      have h3 := hg i
      rw [targetCoordinate, Category.assoc, Category.assoc] at h3
      let e : (Scheme.Modules.pullback X.projection.left).obj (structureModule Point.left) ≅
        structureModule X.total.left := pullbackUnit X.total.left Point.left X.projection.left
      have h4 : e.inv ≫ ((Scheme.Modules.pullback X.projection.left).map
          (show structureModule Point.left ⟶ targetGenerators r from SheafOfModules.ιFree i) ≫
            X.quotient ≫ g) = 0 := h3
      exact (cancel_epi e.inv).1 (h4.trans comp_zero.symm)
    let adj := Scheme.Modules.pullbackPushforwardAdjunction X.projection.left
    have h5 := adj.homEquiv_naturality_left (SheafOfModules.ιFree i) (X.quotient ≫ g)
    rw [h2] at h5
    have h6 := adj.homEquiv_naturality_left (SheafOfModules.ιFree i) (0 : _ ⟶ Z)
    rw [comp_zero] at h6
    exact h5.symm.trans h6
  rw [← cancel_epi X.quotient, h1, comp_zero]

end CoordinateSections

section Family

variable {r : ℕ} {X : ProjectiveBundle Point 0 r (targetGenerators r)} {T : ComplexScheme}
  (F : StableLineFamily r X T)

/-- the coordinate sections of the line bundle on the curve -/
private noncomputable def coordSection (k : Fin (r + 1)) : Γ(curveLine F, ⊤) :=
  localPullback F.map X.tautological ⊤ (targetSection X k)

private theorem isFrameCover_coordSection : IsFrameCover (coordSection F) :=
  isFrameCover_pullbackGlobal F.map fun z => isFrameCover_targetSection X (F.map z)

/-- The geometric fibres of the curve. -/
private theorem fibre_data {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ T.left) :
    HasConstantGlobalSections (pullback.snd F.curve.π p) ∧
      Subsingleton (cohomology (pullback.snd F.curve.π p) (structureModule _) 1) := by
  obtain ⟨-, -, h1, h2, h3⟩ := F.curve.fibers Ω p
  have h1' : IsProperCurve (pullback.snd F.curve.π p) := h1
  have h2' : HasConstantGlobalSections (pullback.snd F.curve.π p) := h2
  exact ⟨h2', subsingleton_cohomology_one_of_genus_eq_zero (pullback.snd F.curve.π p) h3⟩

/-- the coordinate sections on a geometric fibre -/
private noncomputable def fibreSection {Ω : Type} [Field Ω] (p : Spec (.of Ω) ⟶ T.left)
    (k : Fin (r + 1)) :
    Γ((Scheme.Modules.pullback (pullback.fst F.curve.π p)).obj (curveLine F), ⊤) :=
  localPullback (pullback.fst F.curve.π p) (curveLine F) ⊤ (coordSection F k)

/-- On a geometric fibre two of the coordinate sections form a frame cover, and any two which form a
frame cover are a basis. -/
private theorem fibre_basis {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ T.left) :
    (∃ i i', IsFrameCover ![fibreSection F p i, fibreSection F p i']) ∧
      ∀ i i', IsFrameCover ![fibreSection F p i, fibreSection F p i'] → ∀ x, ∃! ab : Ω × Ω,
        globalScalarMap (pullback.snd F.curve.π p) ab.1 • fibreSection F p i +
          globalScalarMap (pullback.snd F.curve.π p) ab.2 • fibreSection F p i' = x := by
  obtain ⟨h0, h0'⟩ := fibre_data F p
  obtain ⟨h1, hL, hdeg⟩ := F.degree Ω p
  have h1' : IsProperCurve (pullback.snd F.curve.π p) := h1
  have hL' : IsLineBundle
      ((Scheme.Modules.pullback (pullback.fst F.curve.π p)).obj (curveLine F)) :=
    (X.isLine.pullback F.map).pullback _
  let e : (Scheme.Modules.pullback (pullback.fst F.curve.π p)).obj (curveLine F) ≅
      (Scheme.Modules.pullback (pullback.fst F.curve.π p ≫ F.map)).obj X.tautological :=
    (Scheme.Modules.pullbackComp (pullback.fst F.curve.π p) F.map).app X.tautological
  have hdeg' : degree (pullback.snd F.curve.π p) _ hL' = 1 :=
    (CurveCohomologyCalculus.degree_eq_of_iso
      (pullback.snd F.curve.π p) e hL' hL).trans hdeg
  exact exists_isFrameCover_pair_and_existsUnique (pullback.snd F.curve.π p) h0' hL' hdeg'
    (isFrameCover_pullbackGlobal _ fun z => isFrameCover_coordSection F _)

/-- Near every point of the base two coordinate sections have frame loci covering the curve. -/
private theorem exists_nbhd (τ : T.left) : ∃ (N : T.left.Opens) (i i' : Fin (r + 1)), τ ∈ N ∧
    F.curve.π ⁻¹ᵁ N ≤ frameLocus (coordSection F i) ⊔ frameLocus (coordSection F i') := by
  have : IsProper F.curve.π := F.curve.proper
  let κ := T.left.residueField τ
  let Ω := AlgebraicClosure κ
  let p : Spec (.of Ω) ⟶ T.left :=
    Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) ≫ T.left.fromSpecResidueField τ
  obtain ⟨⟨i, i', hii⟩, -⟩ := fibre_basis F p
  let D : F.curve.X.Opens := frameLocus (coordSection F i) ⊔ frameLocus (coordSection F i')
  have hcl : IsClosed (F.curve.π '' ((D : Set F.curve.X)ᶜ)) :=
    F.curve.π.isClosedMap _ D.2.isClosed_compl
  refine ⟨⟨(F.curve.π '' ((D : Set F.curve.X)ᶜ))ᶜ, hcl.isOpen_compl⟩, i, i', ?_, ?_⟩
  · rintro ⟨c, hc, hcτ⟩
    apply hc
    obtain ⟨y₀⟩ : Nonempty (Spec (.of Ω)) := inferInstance
    have h1 : p y₀ = τ := by
      change T.left.fromSpecResidueField τ (Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) y₀) = τ
      exact Scheme.fromSpecResidueField_apply _ _
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback c y₀ (hcτ.trans h1.symm)
    rw [← hz]
    obtain ⟨l, hl⟩ := hii z
    fin_cases l
    · exact Or.inl (mem_frameLocus_of_pullbackGlobal _ (isFrameCover_coordSection F) _ hl)
    · exact Or.inr (mem_frameLocus_of_pullbackGlobal _ (isFrameCover_coordSection F) _ hl)
  · intro c hc
    by_contra hcD
    exact hc ⟨c, hcD, rfl⟩

variable {F} in
/-- The sections of the line bundle over the preimage of a small affine open. -/
private theorem basis_affine [IsNoetherian T.left] {N : T.left.Opens} {i i' : Fin (r + 1)}
    (hN : F.curve.π ⁻¹ᵁ N ≤ frameLocus (coordSection F i) ⊔ frameLocus (coordSection F i'))
    {V : T.left.Opens} (hV : IsAffineOpen V) (hVN : V ≤ N) :
    Function.Bijective fun v : Fin 2 → Γ(T.left, V) =>
      ∑ l, (F.curve.π.app V).hom (v l) • restr (curveLine F) (le_top : F.curve.π ⁻¹ᵁ V ≤ ⊤)
        (![coordSection F i, coordSection F i'] l) := by
  have : IsProper F.curve.π := F.curve.proper
  have : Flat F.curve.π := F.curve.flat
  have : IsNoetherianRing Γ(T.left, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hgen : ∀ c ∈ F.curve.π ⁻¹ᵁ V,
      ∃ l, c ∈ frameLocus (![coordSection F i, coordSection F i'] l) := by
    intro c hc
    rcases hN (hVN hc) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  refine FlatDirectImage.bijective_sum_smul F.curve.π hV ![coordSection F i, coordSection F i']
    hgen fun Ω _ _ p hp => ?_
  obtain ⟨-, h1⟩ := fibre_basis F p
  have h2 : IsFrameCover ![fibreSection F p i, fibreSection F p i'] := by
    intro z
    have h3 : (pullback.fst F.curve.π p ≫ F.curve.π) z = (pullback.snd F.curve.π p ≫ p) z := by
      rw [pullback.condition]
    have h4 : pullback.fst F.curve.π p z ∈ F.curve.π ⁻¹ᵁ V := by
      change (pullback.fst F.curve.π p ≫ F.curve.π) z ∈ V
      rw [h3]
      exact hp _
    rcases hN (hVN h4) with h | h
    · exact ⟨0, ((isFrameOn_frameLocus _).pullbackGlobal _).le_frameLocus h⟩
    · exact ⟨1, ((isFrameOn_frameLocus _).pullbackGlobal _).le_frameLocus h⟩
  have h3 := h1 i i' h2
  constructor
  · intro v w hvw
    simp only [Fin.sum_univ_two] at hvw
    have h4 := (h3 _).unique (y₁ := (v 0, v 1)) (y₂ := (w 0, w 1)) hvw rfl
    funext l
    fin_cases l
    · exact congrArg Prod.fst h4
    · exact congrArg Prod.snd h4
  · intro x
    obtain ⟨⟨a, b⟩, hab, -⟩ := h3 x
    refine ⟨![a, b], ?_⟩
    simp only [Fin.sum_univ_two]
    exact hab

end Family

section PulledBackEulerSequence

variable {r : ℕ} {X : ProjectiveBundle Point 0 r (targetGenerators r)} {T : ComplexScheme}
  (F : StableLineFamily r X T)

/-- the pulled-back sum of twisting sheaves -/
private noncomputable abbrev eulerBundle : F.curve.X.Modules :=
  (Scheme.Modules.pullback F.map).obj (targetEulerBundle (r := r) (X := X))

/-- the pulled-back Euler map -/
private noncomputable def eulerMap : structureModule F.curve.X ⟶ eulerBundle F :=
  (pullbackStructureModuleIso F.map).inv ≫ (Scheme.Modules.pullback F.map).map targetEulerMap

/-- the projection to the pulled-back tangent sheaf -/
private noncomputable def eulerQuotient : eulerBundle F ⟶ mapTangent F :=
  (Scheme.Modules.pullback F.map).map (cokernel.π (targetEulerMap (r := r) (X := X)))

/-- the projections of the pulled-back sum -/
private noncomputable def eulerProj (k : Fin (r + 1)) : eulerBundle F ⟶ curveLine F :=
  (Scheme.Modules.pullback F.map).map (Pi.π (fun _ : Fin (r + 1) => X.tautological) k)

/-- the inclusions into the pulled-back sum -/
private noncomputable def eulerIncl (k : Fin (r + 1)) : curveLine F ⟶ eulerBundle F :=
  (Scheme.Modules.pullback F.map).map
    (Pi.lift fun j : Fin (r + 1) => if k = j then 𝟙 X.tautological else 0)

private theorem eulerIncl_proj (k k' : Fin (r + 1)) :
    eulerIncl F k ≫ eulerProj F k' = if k = k' then 𝟙 (curveLine F) else 0 := by
  rw [eulerIncl, eulerProj, ← Functor.map_comp, Pi.lift_comp_π]
  split_ifs
  · exact CategoryTheory.Functor.map_id _ _
  · exact Functor.map_zero _ _ _

private theorem sum_proj_incl : ∑ k, eulerProj F k ≫ eulerIncl F k = 𝟙 (eulerBundle F) := by
  have h1 : ∑ k, Pi.π (fun _ : Fin (r + 1) => X.tautological) k ≫
      (Pi.lift fun j : Fin (r + 1) => if k = j then 𝟙 X.tautological else 0) =
        𝟙 (∏ᶜ fun _ : Fin (r + 1) => X.tautological) := by
    refine Pi.hom_ext _ _ fun j => ?_
    rw [Preadditive.sum_comp, Category.id_comp, Finset.sum_eq_single j]
    · rw [Category.assoc, Pi.lift_comp_π]; simp
    · intro k _ hk
      rw [Category.assoc, Pi.lift_comp_π]; simp [hk]
    · exact fun h => absurd (Finset.mem_univ j) h
  have h2 := congrArg (Scheme.Modules.pullback F.map).map h1
  rw [Functor.map_sum, CategoryTheory.Functor.map_id] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun k _ => (Functor.map_comp _ _ _).symm

private theorem eulerMap_quotient : eulerMap F ≫ eulerQuotient F = 0 := by
  rw [eulerMap, eulerQuotient, Category.assoc, ← Functor.map_comp, cokernel.condition,
    Functor.map_zero, comp_zero]

private theorem eulerProj_eulerMap (k : Fin (r + 1)) (U : F.curve.X.Opens) (a : Γ(F.curve.X, U)) :
    (eulerProj F k).app U (appO (eulerMap F) U a) = a • restr (curveLine F) (le_top : U ≤ ⊤)
        (coordSection F k) := by
  let θ : structureModule F.curve.X ⟶ curveLine F := (pullbackStructureModuleIso F.map).inv ≫
    (Scheme.Modules.pullback F.map).map (targetCoordinate k)
  have h0 : eulerMap F ≫ eulerProj F k = θ := by
    have h1 : targetEulerMap (r := r) (X := X) ≫
        Pi.π (fun _ : Fin (r + 1) => X.tautological) k = targetCoordinate k := Pi.lift_comp_π _ _
    rw [eulerMap, eulerProj, Category.assoc, ← Functor.map_comp, h1]
  have h1 : (eulerProj F k).app U (appO (eulerMap F) U a) = appO θ U a := by rw [← h0]; rfl
  have h2 : appO θ ⊤ (1 : Γ(F.curve.X, ⊤)) = coordSection F k := by
    have h3 : appO θ ⊤ (1 : Γ(F.curve.X, ⊤)) =
        ((Scheme.Modules.pullback F.map).map (targetCoordinate k)).app ⊤
          ((pullbackStructureModuleIso F.map).inv.app ⊤ (1 : Γ(F.curve.X, ⊤))) := rfl
    rw [h3, pullbackStructureModuleIso_inv_app_one]
    exact FractionDescent.pull_map F.map (targetCoordinate k) (U := ⊤) (1 : Γ(X.total.left, ⊤))
  rw [h1, appO_eq_smul, h2]

private theorem mono_eulerMap : Mono (eulerMap F) := by
  refine Preadditive.mono_of_cancel_zero _ fun {Z} g hg => ?_
  refine Scheme.Modules.hom_ext _ _ fun O => ?_
  ext x
  apply appO_injective (coordSection F) (eulerMap F) (eulerProj F) (isFrameCover_coordSection F)
    (eulerProj_eulerMap F)
  refine Eq.trans ?_ (map_zero _).symm
  exact congrArg (fun φ : Z ⟶ eulerBundle F => φ.app O x) hg

private theorem exact_eulerMap : (ShortComplex.mk (eulerMap F) (eulerQuotient F)
    (eulerMap_quotient F)).Exact := by
  let S₀ : ShortComplex X.total.left.Modules :=
    ShortComplex.mk (targetEulerMap (r := r) (X := X)) (cokernel.π _) (cokernel.condition _)
  have h1 : S₀.Exact := ShortComplex.exact_cokernel _
  have h2 : (S₀.map (Scheme.Modules.pullback F.map)).Exact :=
    h1.map_of_epi_of_preservesCokernel (Scheme.Modules.pullback F.map)
      (inferInstanceAs (Epi (cokernel.π _))) inferInstance
  let e : S₀.map (Scheme.Modules.pullback F.map) ≅ ShortComplex.mk (eulerMap F) (eulerQuotient F)
      (eulerMap_quotient F) :=
    ShortComplex.isoMk (S₁ := S₀.map (Scheme.Modules.pullback F.map))
      (S₂ := ShortComplex.mk (eulerMap F) (eulerQuotient F) (eulerMap_quotient F))
        (pullbackStructureModuleIso F.map)
      (Iso.refl _) (Iso.refl _) (by
        change (pullbackStructureModuleIso F.map).hom ≫ eulerMap F = _ ≫ 𝟙 _
        rw [eulerMap, Iso.hom_inv_id_assoc, Category.comp_id]
        rfl) (by
        change 𝟙 _ ≫ eulerQuotient F = _ ≫ 𝟙 _
        rw [Category.comp_id, Category.id_comp]
        rfl)
  exact ShortComplex.exact_of_iso e h2

private theorem epi_eulerQuotient : Epi (eulerQuotient F) :=
  inferInstanceAs (Epi ((Scheme.Modules.pullback F.map).map (cokernel.π _)))

end PulledBackEulerSequence

section DirectImage

variable {r : ℕ} {X : ProjectiveBundle Point 0 r (targetGenerators r)} {T : ComplexScheme}
  (F : StableLineFamily r X T)

/-- the direct image of the pulled-back tangent sheaf -/
private noncomputable abbrev tangentImage : T.left.Modules :=
    (Scheme.Modules.pushforward F.curve.π).obj (mapTangent F)

/-- Candidate basis sections of the direct image. Under the hypotheses of
`comb_tangentSection_bijective`, including the two-coordinate frame cover, their restrictions
form a basis on each affine open inside the neighbourhood. -/
private noncomputable def tangentSection (i i' : Fin (r + 1)) :
    {k : Fin (r + 1) // k ≠ i} ⊕ Fin (r + 1) → Γ(tangentImage F, ⊤) :=
  bas (coordSection F) (eulerQuotient F) (eulerIncl F) i i'

variable {F} in
private theorem comb_tangentSection_bijective [IsNoetherian T.left] {N : T.left.Opens}
    {i i' : Fin (r + 1)}
    (hN : F.curve.π ⁻¹ᵁ N ≤ frameLocus (coordSection F i) ⊔ frameLocus (coordSection F i'))
    (V : T.left.Opens) (hV : IsAffineOpen V) (hVN : V ≤ N) :
    Function.Bijective (comb (tangentSection F i i') V) := by
  have : IsProper F.curve.π := F.curve.proper
  have : Flat F.curve.π := F.curve.flat
  have : IsNoetherianRing Γ(T.left, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hmono := mono_eulerMap F
  have hepi := epi_eulerQuotient F
  have hq0 : ∀ (U : F.curve.X.Opens) (a : Γ(F.curve.X, U)),
      (eulerQuotient F).app U (appO (eulerMap F) U a) = 0 :=
    fun U a => congrArg (fun φ : structureModule F.curve.X ⟶ mapTangent F => appO φ U a)
      (eulerMap_quotient F)
  have hq : ∀ (U : F.curve.X.Opens) (x : Γ(eulerBundle F, U)), (eulerQuotient F).app U x = 0 →
      ∃ a, appO (eulerMap F) U a = x := fun U =>
    ModulesCohomology.exists_app_eq_of_exact (S := ShortComplex.mk (eulerMap F) (eulerQuotient F)
      (eulerMap_quotient F)) (exact_eulerMap F) U
  have hqs : ∀ (U : F.curve.X.Opens) (z : Γ(mapTangent F, U)), ∀ y ∈ U,
      ∃ (V : F.curve.X.Opens) (h : V ≤ U), y ∈ V ∧
        ∃ p : Γ(eulerBundle F, V), (eulerQuotient F).app V p = restr _ h z :=
    fun U z y hy => (Scheme.Modules.Hom.epi_iff_locallySurjective _).1 hepi U z y hy
  have hpi : ∀ (U : F.curve.X.Opens) (x : Γ(eulerBundle F, U)),
      ∑ k, (eulerIncl F k).app U ((eulerProj F k).app U x) = x := by
    intro U x
    have h1 := congrArg (fun φ : eulerBundle F ⟶ eulerBundle F => φ.app U x) (sum_proj_incl F)
    dsimp only at h1
    rw [sum_app] at h1
    exact h1
  have hip : ∀ (k k' : Fin (r + 1)) (U : F.curve.X.Opens) (m : Γ(curveLine F, U)),
      (eulerProj F k').app U ((eulerIncl F k).app U m) = if k = k' then m else 0 := by
    intro k k' U m
    have h1 := congrArg (fun φ : curveLine F ⟶ curveLine F => φ.app U m) (eulerIncl_proj F k k')
    refine h1.trans ?_
    dsimp only
    split_ifs
    · rfl
    · rfl
  -- a finite affine cover of the preimage
  have hcpt : IsCompact ((F.curve.π ⁻¹ᵁ V : F.curve.X.Opens) : Set F.curve.X) :=
    F.curve.π.isCompact_preimage hV.isCompact
  obtain ⟨n, W, l, hWaff, hW, hcov, hl⟩ := exists_finite_affine_cover (S := coordSection F)
    (fun y _ => isFrameCover_coordSection F y) hcpt
  have hτ : Function.Surjective (F.curve.π.app V).hom :=
    (FlatDirectImage.bijective_app F.curve.π hV fun Ω _ _ p _ => (fibre_data F p).1).2
  have hsurj : ∀ z : Γ(mapTangent F, F.curve.π ⁻¹ᵁ V), ∃ p, (eulerQuotient F).app _ p = z :=
    lift_open (coordSection F) (eulerMap F) (eulerQuotient F) (eulerProj F)
      (isFrameCover_coordSection F) (eulerProj_eulerMap F) hq0 hq hqs W hW hcov l hl
      (FlatDirectImage.exists_sub_eq_of_cocycle F.curve.π hV hW hWaff hcov
        fun Ω _ _ p _ => fibre_data F p)
  exact bas_bijective (coordSection F) (eulerMap F) (eulerQuotient F) (eulerProj F) (eulerIncl F)
    (eulerProj_eulerMap F) hq0 hq hpi hip
    (F.curve.π.app V).hom hτ i i' (basis_affine hN hV hVN) hsurj

private theorem isBundle_tangentImage [IsNoetherian T.left] :
    IsBundle (tangentImage F) (2 * r + 1) := by
  intro τ
  obtain ⟨N, i, i', hτ, hN⟩ := exists_nbhd F τ
  have hcard : Fintype.card ({k : Fin (r + 1) // k ≠ i} ⊕ Fin (r + 1)) = 2 * r + 1 := by
    rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    omega
  exact ⟨N, hτ, nonempty_iso (tangentSection F i i' ∘ (Fintype.equivFinOfCardEq hcard).symm)
    fun V hV hVN => comb_reindex_bijective _ _ (comb_tangentSection_bijective hN V hV hVN)⟩

private theorem isBundle_of_iso {Y : Scheme.{0}} {E E' : Y.Modules} (e : E ≅ E') {n : ℕ}
    (h : IsBundle E n) : IsBundle E' n := by
  intro x
  obtain ⟨U, hx, ⟨t⟩⟩ := h x
  exact ⟨U, hx, ⟨(Scheme.Modules.pullback U.ι).mapIso e.symm ≪≫ t⟩⟩

/-- the zeroth direct image with trivial coefficients -/
private noncomputable def deformationIso :
    deformationModule F 0 (SheafOfModules.unit T.left.ringCatSheaf) ≅ tangentImage F :=
  (Scheme.Modules.pushforward F.curve.π).rightDerivedZeroIsoSelf.app _ ≪≫
    (Scheme.Modules.pushforward F.curve.π).mapIso
      (NativeTensorComparisons.tensorIso (Iso.refl _)
        (pullbackStructureModuleIso F.curve.π) ≪≫
        NativeTensorComparisons.tensorRightUnit _ _)

end DirectImage

end MathlibExt.AlgebraicGeometry.StableLineMaps

namespace WantedExt.AlgebraicGeometry.StableLineMapComparisonWanted

open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.AlgebraicBundleGeometry
open MathlibExt.AlgebraicGeometry.StableLineMaps

variable (r : ℕ)
    (X : ProjectiveBundle Point 0 r (targetGenerators r))
    (T : ComplexScheme)

/-- The tangent sheaf of degree-one stable lines: for $r > 0$, the projective space
$\mathbb{P}^r_{\mathbb{C}}$ given as the projective bundle `X` of the free module of rank $r + 1$
over a point and a family $(\pi : C \to T, f)$ of one-pointed genus-zero stable maps of degree one
to $\mathbb{P}^r$ over a Noetherian complex scheme $T$, the sheaf
$\pi_* (f^* T_{\mathbb{P}^r} \otimes \pi^* \mathcal{O}_T)$ is locally free of rank $2r + 1$, where
$T_{\mathbb{P}^r}$ is the cokernel of the Euler map $\mathcal{O} \to \mathcal{O}(1)^{r+1}$. -/
public theorem relative_map_tangent_bundle (_positive : 0 < r) [IsNoetherian T.left]
    (F : StableLineFamily r X T) :
    IsBundle (deformationModule F 0 (SheafOfModules.unit T.left.ringCatSheaf)) (2 * r + 1) :=
  isBundle_of_iso (deformationIso F).symm (isBundle_tangentImage F)

end WantedExt.AlgebraicGeometry.StableLineMapComparisonWanted
