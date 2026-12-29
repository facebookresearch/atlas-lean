/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleIntermediateGrowth.TileGroupGrowth
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Simple quotients of the tile group

## Main definitions

* `selfHomBase`: the self-similarity of `baseGroup`, an injective endomorphism.
* `conjBase u`: conjugation of `baseGroup` by a connector permutation.

## Main results

* `exists_isSimpleGroup_quotient`: a nontrivial finitely generated group has a simple quotient.
* `exists_many_short_elements`: for some `D` and all `j`, at least `2 ^ 2 ^ j` elements of length at
  most `D ^ j` of `baseGroup` lie in the alternating groups of the levels.
* `mk_conjBase_injOn`: if a normal subgroup `N` of `baseGroup` does not contain the generator
  `(u, a)`, then `conjBase u` followed by the projection to the quotient by `N` is injective on the
  union of the alternating groups of all levels.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SimpleIntermediateGrowth

open Equiv

/-! ### Simple quotients of finitely generated groups -/

/-- A nontrivial finitely generated group has a simple quotient. -/
theorem exists_isSimpleGroup_quotient {G : Type*} [Group G] [Nontrivial G] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (N : Subgroup G) (_ : N.Normal), IsSimpleGroup (G ⧸ N) := by
  classical
  have hub : ∀ c ⊆ {N : Subgroup G | N.Normal ∧ N ≠ ⊤}, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ {N : Subgroup G | N.Normal ∧ N ≠ ⊤}, ∀ z ∈ c, z ≤ ub := by
    intro c hc hchain y hy
    have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
    refine ⟨sSup c, ⟨⟨fun x hx g => ?_⟩, fun htop => ?_⟩, fun z hz => le_sSup hz⟩
    · -- the union of a chain of normal subgroups is normal
      rw [Subgroup.mem_sSup_of_directedOn ⟨y, hy⟩ hdir] at hx ⊢
      obtain ⟨M, hM, hx⟩ := hx
      exact ⟨M, hM, (hc hM).1.conj_mem x hx g⟩
    · -- the union of a chain of proper subgroups is proper
      have h1 : ∀ T : Finset G, ∃ M ∈ c, ∀ x ∈ T, x ∈ M := by
        intro T
        induction T using Finset.induction_on with
        | empty => exact ⟨y, hy, by simp⟩
        | insert a T _ ih =>
          obtain ⟨M, hM, hT⟩ := ih
          have ha : a ∈ sSup c := by rw [htop]; trivial
          rw [Subgroup.mem_sSup_of_directedOn ⟨y, hy⟩ hdir] at ha
          obtain ⟨M', hM', ha⟩ := ha
          obtain ⟨M'', hM'', h2, h3⟩ := hdir M hM M' hM'
          refine ⟨M'', hM'', fun x hx => ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact h3 ha
          · exact h2 (hT x hx)
      obtain ⟨M, hM, hSM⟩ := h1 S
      refine (hc hM).2 (eq_top_iff.2 ?_)
      rw [← hS, Subgroup.closure_le]
      exact hSM
  obtain ⟨N, -, hN⟩ := zorn_le_nonempty₀ {N : Subgroup G | N.Normal ∧ N ≠ ⊤} hub ⊥
    ⟨inferInstance, bot_ne_top⟩
  obtain ⟨hNn, hNt⟩ := hN.prop
  refine ⟨N, hNn, ?_⟩
  have hnt : Nontrivial (G ⧸ N) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    exact hNt (QuotientGroup.subgroup_eq_top_of_subsingleton N h)
  refine { eq_bot_or_eq_top_of_normal := fun H hH => ?_ }
  have h1 : N ≤ H.comap (QuotientGroup.mk' N) := by
    intro x hx
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
    exact H.one_mem
  by_cases h2 : H.comap (QuotientGroup.mk' N) = ⊤
  · right
    rw [eq_top_iff]
    intro x _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N x
    have : x ∈ H.comap (QuotientGroup.mk' N) := by rw [h2]; trivial
    exact this
  · left
    have h3 := hN.le_of_ge ⟨hH.comap _, h2⟩ h1
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N x
    have h4 : x ∈ N := h3 hx
    rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 h4]

/-! ### Many elements of small length -/

/- The restriction of the self-similarity to the tile group. -/
private noncomputable def selfHomBase : baseGroup →* baseGroup :=
  ((selfHom baseEnds).comp baseGroup.subtype).codRestrict baseGroup fun x =>
    selfHom_mem_tileGroup (by simp) baseEnds x.2

/-- For some `D ≥ 1`, every `j` gives `2 ^ 2 ^ j` distinct level elements of length `≤ D ^ j`. -/
theorem exists_many_short_elements : ∃ D : ℕ, 1 ≤ D ∧ ∀ j : ℕ, ∃ F : Finset baseGroup,
    2 ^ 2 ^ j ≤ F.card ∧ ∀ x ∈ F, baseGen.wordLength x ≤ D ^ j ∧
      ∃ k, (x : Perm (ℕ × Fin 8)) ∈ levelAlt k (Fin 8) := by
  classical
  obtain ⟨C, hC⟩ :=
    Group.Generators.exists_wordLength_le_mul_of_monoidHom baseGen baseGen selfHomBase
  let c : baseGroup := ⟨shiftElt (Fin 8), levelAlt_le_tileGroup (by simp) baseEnds 1 shiftElt_mem⟩
  refine ⟨2 * C + 2 * baseGen.wordLength c + 1, by omega, fun j => ?_⟩
  set D := 2 * C + 2 * baseGen.wordLength c + 1 with hD
  induction j with
  | zero =>
    have ha : tri (0 : Fin 8) 1 2 ∈ alternatingGroup (Fin 8) :=
      tri_mem_alternatingGroup (by decide) (by decide)
    let a : baseGroup := ⟨diag ℕ (tri (0 : Fin 8) 1 2), diag_mem baseEnds ha⟩
    have ha1 : a ≠ 1 := by
      intro h
      have h1 : diag ℕ (tri (0 : Fin 8) 1 2) (0, 0) = (0, 0) := by
        have := congrArg Subtype.val h
        change diag ℕ (tri (0 : Fin 8) 1 2) = 1 at this
        rw [this, Perm.one_apply]
      rw [diag_apply] at h1
      exact absurd (congrArg Prod.snd h1) (by decide)
    refine ⟨{1, a}, by rw [Finset.card_pair ha1.symm]; norm_num, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨by simp, 0, one_mem _⟩
    · rw [Finset.mem_singleton] at hx
      subst hx
      refine ⟨?_, 0, diag_mem_levelAlt_zero ha⟩
      rw [pow_zero, baseGen.wordLength_le_iff]
      refine ⟨[(((false, false, false), ⟨_, ha⟩), true)], by simp, ?_⟩
      rw [Group.Generators.wordProd_singleton]
      refine Subtype.ext ?_
      change connPerm baseEnds (false, false, false) * diag ℕ (tri (0 : Fin 8) 1 2) *
        (connPerm baseEnds (false, false, false))⁻¹ = diag ℕ (tri (0 : Fin 8) 1 2)
      rw [connPerm, Matching.lift_one]; simp
  | succ j ih =>
    obtain ⟨F, hF, hF'⟩ := ih
    refine ⟨(F ×ˢ F).image fun x => selfHomBase x.1 * (c * selfHomBase x.2 * c⁻¹), ?_, ?_⟩
    · rw [Finset.card_image_of_injective, Finset.card_product]
      · calc 2 ^ 2 ^ (j + 1) = 2 ^ 2 ^ j * 2 ^ 2 ^ j := by rw [← pow_add]; congr 1; ring
          _ ≤ F.card * F.card := Nat.mul_le_mul hF hF
      · rintro ⟨x, y⟩ ⟨x', y'⟩ h
        have h1 := congrArg Subtype.val h
        obtain ⟨h2, h3⟩ := selfHom_mul_injective baseEnds (σ := (x : Perm (ℕ × Fin 8))) (σ' := x')
          (τ := y) (τ' := y') h1
        exact Prod.ext (Subtype.ext h2) (Subtype.ext h3)
    · intro z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_product] at hxy
      obtain ⟨hx, k, hk⟩ := hF' x hxy.1
      obtain ⟨hy, k', hk'⟩ := hF' y hxy.2
      constructor
      · have h1 := baseGen.wordLength_mul_le (selfHomBase x) (c * selfHomBase y * c⁻¹)
        have h2 := baseGen.wordLength_mul_le (c * selfHomBase y) c⁻¹
        have h3 := baseGen.wordLength_mul_le c (selfHomBase y)
        rw [Group.Generators.wordLength_inv] at h2
        have h4 := (hC x).trans (Nat.mul_le_mul_left C hx)
        have h5 := (hC y).trans (Nat.mul_le_mul_left C hy)
        have h6 : 1 ≤ D ^ j := Nat.one_le_pow _ _ (by omega)
        calc baseGen.wordLength (selfHomBase x * (c * selfHomBase y * c⁻¹))
            ≤ 2 * (C * D ^ j) + 2 * baseGen.wordLength c := by omega
          _ ≤ 2 * (C * D ^ j) + 2 * baseGen.wordLength c * D ^ j :=
              Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h6) _
          _ ≤ D ^ (j + 1) := by rw [pow_succ, hD]; ring_nf; omega
      · refine ⟨max (k + 1) (max (k' + 1) 1), ?_⟩
        have h1 : selfHom baseEnds (x : Perm (ℕ × Fin 8)) ∈
            levelAlt (max (k + 1) (max (k' + 1) 1)) (Fin 8) :=
          levelAlt_mono (le_max_left _ _) (selfHom_mem_levelAlt baseEnds k hk)
        have h2 : selfHom baseEnds (y : Perm (ℕ × Fin 8)) ∈
            levelAlt (max (k + 1) (max (k' + 1) 1)) (Fin 8) :=
          levelAlt_mono ((le_max_left _ _).trans (le_max_right _ _))
            (selfHom_mem_levelAlt baseEnds k' hk')
        have h3 : shiftElt (Fin 8) ∈ levelAlt (max (k + 1) (max (k' + 1) 1)) (Fin 8) :=
          levelAlt_mono ((le_max_right _ _).trans (le_max_right _ _)) shiftElt_mem
        exact mul_mem h1 (mul_mem (mul_mem h3 h2) (inv_mem h3))

/-! ### The simple quotient -/

/-- Conjugation of the tile group by a connector permutation. -/
noncomputable def conjBase (u : Conn) : baseGroup →* baseGroup :=
  ((MulAut.conj (connPerm baseEnds u)).toMonoidHom.comp baseGroup.subtype).codRestrict baseGroup
    fun x => conj_mem_tileGroup baseEnds u x.2

/- If a normal subgroup `N` of the tile group does not contain all the conjugates by `u` of the
smallest alternating group, then conjugation by `u` maps the union of the alternating groups of all
levels injectively to the quotient by `N`. -/
/-- If a generator for `u` is outside `N`, conjugation by `u` embeds the level union modulo `N`. -/
lemma mk_conjBase_injOn {N : Subgroup baseGroup} [hN : N.Normal] {u : Conn}
    {a : alternatingGroup (Fin 8)}
    (ha : baseGen.val (u, a) ∉ N) {x y : baseGroup} {k k' : ℕ}
    (hx : (x : Perm (ℕ × Fin 8)) ∈ levelAlt k (Fin 8))
    (hy : (y : Perm (ℕ × Fin 8)) ∈ levelAlt k' (Fin 8))
    (hxy : QuotientGroup.mk' N (conjBase u x) = QuotientGroup.mk' N (conjBase u y)) : x = y := by
  have hx' := levelAlt_mono (W := Fin 8) (le_max_left k k') hx
  have hy' := levelAlt_mono (W := Fin 8) (le_max_right k k') hy
  generalize max k k' = m at hx' hy'
  by_contra hne
  have h1 : conjBase u (x⁻¹ * y) ∈ N := by
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_mul, map_inv, map_inv,
      hxy, inv_mul_cancel]
  have h2 := levelAlt_le_of_normalized (W := Fin 8) (by simp) m
    ((N.comap (conjBase u)).map baseGroup.subtype) (fun g hg z hz => by
      obtain ⟨z, hz, rfl⟩ := hz
      have hgT : g ∈ baseGroup := levelAlt_le_tileGroup (by simp) baseEnds m hg
      refine ⟨⟨g, hgT⟩ * z * ⟨g, hgT⟩⁻¹, ?_, rfl⟩
      exact (hN.comap (conjBase u)).conj_mem z hz ⟨g, hgT⟩)
    (x := ((x⁻¹ * y : baseGroup) : Perm (ℕ × Fin 8))) (mul_mem (inv_mem hx') hy')
    (fun h => hne (by
      have : x⁻¹ * y = 1 := Subtype.ext h
      exact inv_mul_eq_one.1 this)) ⟨_, h1, rfl⟩
  have h3 := h2 (levelAlt_mono (W := Fin 8) (Nat.zero_le m) (diag_mem_levelAlt_zero a.2))
  obtain ⟨z, hz, hz'⟩ := h3
  refine ha ?_
  have h4 : conjBase u z = baseGen.val (u, a) := by
    refine Subtype.ext ?_
    change connPerm baseEnds u * (z : Perm (ℕ × Fin 8)) * (connPerm baseEnds u)⁻¹ = _
    rw [show (z : Perm (ℕ × Fin 8)) = diag ℕ (a : Perm (Fin 8)) from hz']
    rfl
  rw [← h4]; exact hz

/-- For any natural `A` and `E`, some `j` satisfies `A * E ^ j < 2 ^ 2 ^ j`. -/
lemma exists_lt_two_pow_two_pow (A E : ℕ) : ∃ j : ℕ, A * E ^ j < 2 ^ 2 ^ j := by
  have h1 : A * E ^ (2 * (A + 2 * E + 1)) < 2 ^ 2 ^ (2 * (A + 2 * E + 1)) := by
    set m := A + 2 * E + 1 with hm
    have hA : A < 2 ^ A := Nat.lt_two_pow_self
    have hE : E ≤ 2 ^ E := Nat.lt_two_pow_self.le
    have hm2 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have h2 : A + E * (2 * m) ≤ 2 ^ (2 * m) := by
      calc A + E * (2 * m) ≤ (m + 1) * (m + 1) := by nlinarith
        _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hm2 hm2
        _ = 2 ^ (2 * m) := by rw [← pow_add]; congr 1; ring
    calc A * E ^ (2 * m) ≤ A * (2 ^ E) ^ (2 * m) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE _)
      _ < 2 ^ A * (2 ^ E) ^ (2 * m) := Nat.mul_lt_mul_of_pos_right hA (by positivity)
      _ = 2 ^ (A + E * (2 * m)) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) h2
  exact ⟨_, h1⟩

/-- Mapping generators by a surjective homomorphism maps the product of each word accordingly. -/
lemma wordProd_map {G H ι : Type*} [Group G] [Group H] (P : Group.Generators G ι) (φ : G →* H)
    (hφ : Function.Surjective φ) (l : List (ι × Bool)) :
    (P.map φ hφ).wordProd l = φ (P.wordProd l) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨i, b⟩ := a
    rw [Group.Generators.wordProd_cons, Group.Generators.wordProd_cons, map_mul, ih]
    cases b <;> simp

end MathlibExt.GroupTheory.SimpleIntermediateGrowth
