/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.FacePairs
public import MathlibExt.AlgebraicTopology.CategoricalCocartesianSections

/-!
# Outer horns with degenerate first edge

Use four vertices before the tail. Duplicate the second vertex on the face
013 and the first on 023. They agree on 03, and the whole prefix is constant.
Attach pairs first at vertex 3 on proper tails, then at vertex 2 on the
full tail. The desired simplex uses 01 and the tail.
-/

open CategoryTheory Opposite SSet SSet.stdSimplex
open scoped Simplicial

universe u

namespace MathlibExt.AlgebraicTopology.CategoricalCocartesianSections

namespace IdentityHorn

variable {n : ℕ}

private abbrev omitFace (j : Fin (n + 1)) : (Δ[n] : SSet.{u}).Subcomplex :=
  face {j}ᶜ

private lemma le_omitFace (S : Finset (Fin (n + 1))) (j : Fin (n + 1)) :
    face.{u} S ≤ omitFace j ↔ j ∉ S := by
  rw [omitFace, face_le_face_iff]
  simp [Finset.subset_iff]

private def properTail (n : ℕ) : (Δ[n + 4] : SSet.{u}).Subcomplex :=
  ⨆ i : {i : Fin (n + 5) // 4 ≤ i.val}, omitFace i.val

private lemma mem_properTail {d : ℕ} (x : (Δ[n + 4] : SSet.{u}) _⦋d⦌) :
    x ∈ (properTail n).obj _ ↔ ∃ i : Fin (n + 5), 4 ≤ i.val ∧ ∀ j, x j ≠ i := by
  simp [properTail, omitFace]

private lemma le_properTail (S : Finset (Fin (n + 5))) :
    face.{u} S ≤ properTail n ↔ ∃ i : Fin (n + 5), 4 ≤ i.val ∧ i ∉ S := by
  have : Nonempty {i : Fin (n + 5) // 4 ≤ i.val} := ⟨⟨⟨4, by omega⟩, le_rfl⟩⟩
  simp [properTail, face_le_iSup_iff, le_omitFace]

private def firstFour (n : ℕ) : (Δ[n + 4] : SSet.{u}).Subcomplex :=
  face (Finset.univ.filter fun i => i.val < 4)

private lemma le_prefix (S : Finset (Fin (n + 5))) :
    face.{u} S ≤ firstFour n ↔ ∀ i ∈ S, i.val < 4 := by
  simp [firstFour, face_le_face_iff, Finset.subset_iff]

private abbrev c {n : ℕ} : Fin (n + 5) := ⟨2, by omega⟩
private abbrev d {n : ℕ} : Fin (n + 5) := ⟨3, by omega⟩

private abbrev left (n : ℕ) :=
  (properTail.{u} n ⊔ omitFace d) ⊓ omitFace 1

private abbrev right (n : ℕ) := properTail.{u} n ⊓ omitFace c

private abbrev start (n : ℕ) := left.{u} n ⊔ right n ⊔ firstFour n

private abbrev middle (n : ℕ) := properTail.{u} n ⊔ (omitFace d ⊓ omitFace 1)

private abbrev finish (n : ℕ) := properTail.{u} n ⊔ omitFace d

private lemma start_le (n : ℕ) : start.{u} n ≤ middle n := by
  have h : firstFour.{u} n ≤ properTail n := by
    rw [firstFour, le_properTail]
    exact ⟨⟨4, by omega⟩, by simp⟩
  rintro i x ((⟨h₁ | h₁, h₂⟩ | h₃) | h₄)
  · exact Or.inl h₁
  · exact Or.inr ⟨h₁, h₂⟩
  · exact Or.inl h₃.1
  · exact Or.inl (h _ h₄)

private lemma middle_le (n : ℕ) : middle.{u} n ≤ finish n :=
  sup_le_sup_left inf_le_left _

private lemma first_stage (n : ℕ) :
    innerAnodyneExtensions (Subcomplex.homOfLE (start_le.{u} n)) := by
  apply innerAnodyneExtensions_of_face_pairs _ d
  intro S h h'
  have hbval : (1 : Fin (n + 4 + 1)).val = 1 := by simp
  have hcval : (@c n).val = 2 := rfl
  have hdval : (@d n).val = 3 := rfl
  simp only [start, left, right, middle, face_le_sup_iff, le_inf_iff,
    le_omitFace, le_properTail, le_prefix] at h h' ⊢
  have ht : ∃ i : Fin (n + 5), 4 ≤ i.val ∧ i ∉ S := by tauto
  have hb : 1 ∈ S := by_contra fun hn => h' (.inl (.inl ⟨.inl ht, hn⟩))
  have hc : c ∈ S := by_contra fun hn => h' (.inl (.inr ⟨ht, hn⟩))
  obtain ⟨i, hi, his⟩ := ht
  obtain ⟨j, hjs, hj⟩ : ∃ j ∈ S, 4 ≤ j.val := by
    by_contra! hs
    exact h' (Or.inr hs)
  refine ⟨⟨1, hb, by omega⟩, ⟨j, hjs, by omega⟩, Or.inl ⟨i, hi, ?_⟩, ?_⟩
  · simp [his, show i ≠ d by omega]
  · have h₁ : 1 ∈ S.erase d := Finset.mem_erase.mpr ⟨by omega, hb⟩
    have h₂ : c ∈ S.erase d := Finset.mem_erase.mpr ⟨by omega, hc⟩
    have hj' : j ∈ S.erase d := Finset.mem_erase.mpr ⟨by omega, hjs⟩
    exact fun hh => hh.elim (fun h => h.elim (fun a => a.2 h₁) (fun a => a.2 h₂))
      (fun h => hj.not_gt (h _ hj'))

private lemma second_stage (n : ℕ) :
    innerAnodyneExtensions (Subcomplex.homOfLE (middle_le.{u} n)) := by
  apply innerAnodyneExtensions_of_face_pairs _ c
  intro S h h'
  have hbval : (1 : Fin (n + 4 + 1)).val = 1 := by simp
  have hcval : (@c n).val = 2 := rfl
  have hdval : (@d n).val = 3 := rfl
  simp only [middle, finish, face_le_sup_iff, le_inf_iff, le_omitFace, le_properTail] at h h' ⊢
  have hd : d ∉ S := h.resolve_left (fun ht => h' (.inl ht))
  have hb : 1 ∈ S := by_contra fun hn => h' (.inr ⟨hd, hn⟩)
  have ht (i : Fin (n + 5)) (hi : 4 ≤ i.val) : i ∈ S :=
    by_contra fun hn => h' (Or.inl ⟨i, hi, hn⟩)
  let j : Fin (n + 5) := ⟨4, by omega⟩
  refine ⟨⟨1, hb, by omega⟩, ⟨j, ht j (by simp [j]), by change 2 < (4 : ℕ); decide⟩,
    Or.inr (by simp [hd, show (@d n) ≠ c by omega]), ?_⟩
  rintro (⟨i, hi, hn⟩ | ⟨_, hn⟩)
  · exact hn (Finset.mem_erase.mpr ⟨by omega, ht i hi⟩)
  · exact hn (Finset.mem_erase.mpr ⟨by omega, hb⟩)

private def collapse (r : Bool) (n : ℕ) : ⦋n + 4⦌ ⟶ ⦋n + 2⦌ :=
  SimplexCategory.Hom.mk <| show Fin (n + 5) →o Fin (n + 3) from
    { toFun := fun i => ⟨if r ∧ 0 < i.val then max 1 (i.val - 2) else i.val - 2, by
        split <;> omega⟩
      monotone' := by
        intro i j h
        change (⟨_, _⟩ : Fin (n + 3)) ≤ ⟨_, _⟩
        simp only [Fin.mk_le_mk]
        split_ifs <;> grind }

private def skip (n : ℕ) : ⦋n + 2⦌ ⟶ ⦋n + 4⦌ :=
  SimplexCategory.Hom.mk <| show Fin (n + 3) →o Fin (n + 5) from
    { toFun := fun i => ⟨if i.val < 2 then i.val else i.val + 2, by split <;> omega⟩
      monotone' := by
        intro i j h
        change (⟨_, _⟩ : Fin (n + 5)) ≤ ⟨_, _⟩
        simp only [Fin.mk_le_mk]
        split_ifs <;> omega }

private lemma collapse_val (r : Bool) (i : Fin (n + 5)) :
    ((collapse r n).toOrderHom i).val =
      if r ∧ 0 < i.val then max 1 (i.val - 2) else i.val - 2 := rfl

private lemma skip_val (i : Fin (n + 3)) :
    ((skip n).toOrderHom i).val = if i.val < 2 then i.val else i.val + 2 := rfl

private lemma mem_omitFace {m : ℕ} {x : (Δ[n] : SSet.{u}) _⦋m⦌} (j : Fin (n + 1)) :
    x ∈ (omitFace j).obj _ ↔ ∀ i, x i ≠ j := by
  simp [omitFace]

private lemma collapse_mem {m : ℕ} (r : Bool) (x : (Δ[n + 4] : SSet.{u}) _⦋m⦌)
    (h : x ∈ (properTail n).obj _ ∨ r = false ∧ x ∈ (omitFace d).obj _) :
    (stdSimplex.map (collapse r n)).app _ x ∈ Λ[n + 2, 0].obj _ := by
  rw [mem_horn_iff_notMem_range]
  rcases h with h | ⟨rfl, h⟩
  · obtain ⟨i, hi, h⟩ := (mem_properTail x).mp h
    refine ⟨⟨i.val - 2, by omega⟩, by simp [Fin.ext_iff]; omega, ?_⟩
    rintro ⟨j, hj⟩
    have he : ((collapse r n).toOrderHom (x j)).val = i.val - 2 := congrArg Fin.val hj
    rw [collapse_val] at he
    exact h j (by split at he <;> omega)
  · have hd := (mem_omitFace d).mp h
    refine ⟨⟨1, by omega⟩, by simp, ?_⟩
    rintro ⟨j, hj⟩
    have he : ((collapse false n).toOrderHom (x j)).val = 1 := congrArg Fin.val hj
    have hdval : (@d n).val = 3 := rfl
    simp [collapse_val] at he
    exact hd j (by omega)

private def collapseLeft (n : ℕ) : (left.{u} n).toSSet ⟶ Λ[n + 2, 0] :=
  Subcomplex.lift ((left n).ι ≫ stdSimplex.map (collapse false n)) (by
    rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
    exact collapse_mem _ _ (x.property.1.imp_right (fun h => ⟨rfl, h⟩)))

private def collapseRight (n : ℕ) : (right.{u} n).toSSet ⟶ Λ[n + 2, 0] :=
  Subcomplex.lift ((right n).ι ≫ stdSimplex.map (collapse true n)) (by
    rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
    exact collapse_mem _ _ (Or.inl x.property.1))

private lemma agree (n : ℕ) :
    Subcomplex.homOfLE (inf_le_left : left.{u} n ⊓ right n ≤ _) ≫ collapseLeft n =
      Subcomplex.homOfLE inf_le_right ≫ collapseRight n := by
  ext ⟨⟨m⟩⟩ x
  apply Subtype.ext
  apply stdSimplex.ext
  intro i
  have hb := (mem_omitFace 1).mp x.property.1.2 i
  have hc := (mem_omitFace c).mp x.property.2.2 i
  have hbval : (1 : Fin (n + 5)).val = 1 := by simp
  have hcval : (@c n).val = 2 := rfl
  apply Fin.ext
  change ((collapse false n).toOrderHom (x.val i)).val =
    ((collapse true n).toOrderHom (x.val i)).val
  simp only [collapse_val]
  split_ifs <;> omega

private lemma small_image {m : ℕ} {x : (Δ[n + 4] : SSet.{u}) _⦋m⦌}
    (hx : x ∈ (firstFour n).obj _) (r : Bool) :
    ∃ t : Δ[1] _⦋m⦌, (firstEdge n).app _ t = (stdSimplex.map (collapse r n)).app _ x := by
  have hx' : ∀ i, (x i).val < 4 := by simpa [firstFour] using hx
  let y := (collapse r n).toOrderHom.comp (asOrderHom x)
  have hy (i) : (y i).val < 2 := by
    change ((collapse r n).toOrderHom (x i)).val < 2
    have := hx' i
    rw [collapse_val]
    split <;> omega
  let z : Fin (m + 1) →o Fin 2 :=
    ⟨fun i => ⟨(y i).val, hy i⟩, fun _ _ h => y.monotone h⟩
  refine ⟨objMk z, ?_⟩
  apply stdSimplex.ext
  intro i
  apply Fin.ext
  change ((QuasicategoricalModels.edgeInclusion (0 : Fin (n + 3)) 1
    (Fin.zero_le _)).toOrderHom (z i)).val = (z i).val
  generalize z i = j
  fin_cases j
  · rfl
  · change (1 : Fin (n + 3)).val = 1
    simp

private lemma skip_finish (n : ℕ) :
    Subcomplex.range (stdSimplex.{u}.map (skip n)) ≤ finish n := by
  rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
  right
  rw [mem_omitFace]
  intro i h
  have he : ((skip n).toOrderHom (x i)).val = 3 := congrArg Fin.val h
  rw [skip_val] at he
  split at he <;> omega

private lemma skip_start {m : ℕ} (x : (Λ[n + 2, 0] : SSet.{u}) _⦋m⦌) :
    let y := (stdSimplex.map (skip n)).app _ x.val
    (y ∈ (left n).obj _ ∧ (stdSimplex.map (collapse false n)).app _ y = x.val) ∨
    (y ∈ (right n).obj _ ∧ (stdSimplex.map (collapse true n)).app _ y = x.val) := by
  intro y
  have hv (i) : (y i).val = if (x.val i).val < 2 then (x.val i).val else (x.val i).val + 2 :=
    skip_val _
  have hcval : (@c n).val = 2 := rfl
  have hbval : (1 : Fin (n + 5)).val = 1 := by simp
  obtain ⟨j, hj, hj'⟩ := (mem_horn_iff_notMem_range _ _).mp x.property
  have hj₀ : j.val ≠ 0 := fun h => hj (Fin.ext h)
  have hne (i) : x.val i ≠ j := fun h => hj' ⟨i, h⟩
  by_cases hj₁ : j.val = 1
  · left
    refine ⟨⟨skip_finish n _ ⟨x.val, rfl⟩, (mem_omitFace 1).mpr ?_⟩, ?_⟩
    · intro i
      have := hne i
      have hi := hv i
      split at hi <;> omega
    · apply stdSimplex.ext
      intro i
      apply Fin.ext
      change ((collapse false n).toOrderHom (y i)).val = (x.val i).val
      have := hne i
      simp only [collapse_val, hv]
      split_ifs <;> omega
  · right
    refine ⟨⟨(mem_properTail y).mpr ⟨⟨j.val + 2, by omega⟩, by simp; omega, ?_⟩,
      (mem_omitFace c).mpr ?_⟩, ?_⟩
    · intro i
      have := hne i
      have hi := hv i
      intro he
      have hv' : (y i).val = j.val + 2 := congrArg Fin.val he
      split at hi <;> omega
    · intro i
      have hi := hv i
      split at hi <;> omega
    · apply stdSimplex.ext
      intro i
      apply Fin.ext
      change ((collapse true n).toOrderHom (y i)).val = (x.val i).val
      simp only [collapse_val, hv, true_and]
      split_ifs <;> omega

open CategoryTheory.Limits

private lemma compatible {E : SSet.{u}} (a : (Λ[n + 2, 0] : SSet.{u}) ⟶ E)
    (j : Δ[1] ⟶ (Λ[n + 2, 0] : SSet.{u})) (hj : j ≫ Λ[n + 2, 0].ι = firstEdge n)
    (x : E _⦋0⦌) (he : j ≫ a = SSet.const x)
    {m : ℕ} (s : (Δ[n + 4] : SSet.{u}) _⦋m⦌) (hs : s ∈ (firstFour n).obj _)
    (r : Bool) (h : (stdSimplex.map (collapse r n)).app _ s ∈ Λ[n + 2, 0].obj _) :
    a.app _ ⟨(stdSimplex.map (collapse r n)).app _ s, h⟩ =
      (SSet.const x : Δ[n + 4] ⟶ E).app _ s := by
  obtain ⟨t, ht⟩ := small_image hs r
  have ht' : j.app _ t = ⟨(stdSimplex.map (collapse r n)).app _ s, h⟩ := by
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom (congr_app hj _) t).trans ht
  rw [← ht']
  exact ConcreteCategory.congr_hom (congr_app he _) t

private theorem extend {E : SSet.{u}} [Quasicategory E] (a : (Λ[n + 2, 0] : SSet.{u}) ⟶ E)
    (j : Δ[1] ⟶ (Λ[n + 2, 0] : SSet.{u})) (hj : j ≫ Λ[n + 2, 0].ι = firstEdge n)
    (x : E _⦋0⦌) (he : j ≫ a = SSet.const x) :
    ∃ g : (finish n).toSSet ⟶ E,
      Subcomplex.homOfLE (show left n ≤ finish n from inf_le_left) ≫ g = collapseLeft n ≫ a ∧
      Subcomplex.homOfLE (show right n ≤ finish n from inf_le_left.trans le_sup_left) ≫ g =
        collapseRight n ≫ a := by
  let A := left.{u} n ⊔ right n
  have sq : Subcomplex.BicartSq (left n ⊓ right n) (left n) (right n) A := ⟨rfl, rfl⟩
  have po := Subcomplex.BicartSq.isPushout sq
  let f := po.desc (collapseLeft n) (collapseRight n) (agree n)
  have hl : Subcomplex.homOfLE (le_sup_left : left n ≤ A) ≫ f = collapseLeft n :=
    po.inl_desc _ _ _
  have hr : Subcomplex.homOfLE (le_sup_right : right n ≤ A) ≫ f = collapseRight n :=
    po.inr_desc _ _ _
  have sq' : Subcomplex.BicartSq (A ⊓ firstFour n) A (firstFour n) (start n) := ⟨rfl, rfl⟩
  have po' := Subcomplex.BicartSq.isPushout sq'
  have w : Subcomplex.homOfLE sq'.le₁₂ ≫ f ≫ a =
      Subcomplex.homOfLE sq'.le₁₃ ≫ SSet.const x := by
    ext ⟨⟨m⟩⟩ t
    rcases t.property.1 with h | h
    · have hf := ConcreteCategory.congr_hom (congr_app hl _) ⟨t.val, h⟩
      exact (congrArg (fun v => a.app _ v) hf).trans
        (compatible a j hj x he t.val t.property.2 false
          ((collapseLeft n).app _ ⟨t.val, h⟩).property)
    · have hf := ConcreteCategory.congr_hom (congr_app hr _) ⟨t.val, h⟩
      exact (congrArg (fun v => a.app _ v) hf).trans
        (compatible a j hj x he t.val t.property.2 true
          ((collapseRight n).app _ ⟨t.val, h⟩).property)
  let u := po'.desc (f ≫ a) (SSet.const x) w
  let i := Subcomplex.homOfLE ((start_le.{u} n).trans (middle_le n))
  have hi : innerAnodyneExtensions i :=
    innerAnodyneExtensions.comp_mem _ _ (first_stage n) (second_stage n)
  have : HasLiftingProperty i (terminal.from E) := hi _ (mem_innerFibrations _)
  have l : CommSq u i (terminal.from E) (terminal.from _) := ⟨by simp⟩
  have hg : (Subcomplex.homOfLE sq'.le₂₄ ≫ i) ≫ l.lift = f ≫ a := by
    rw [Category.assoc, l.fac_left]
    exact po'.inl_desc _ _ _
  refine ⟨l.lift, ?_, ?_⟩
  · simpa only [← Category.assoc, i, Subcomplex.homOfLE_comp, hl] using
      congrArg (fun t => Subcomplex.homOfLE sq.le₂₄ ≫ t) hg
  · simpa only [← Category.assoc, i, Subcomplex.homOfLE_comp, hr] using
      congrArg (fun t => Subcomplex.homOfLE sq.le₃₄ ≫ t) hg

end IdentityHorn

open IdentityHorn

/-- In a quasicategory a zero horn of dimension at least two whose
first edge is constant extends to the standard simplex. -/
public theorem fill_identity_horn {E : SSet.{u}} [Quasicategory E] {n : ℕ}
    (a : (Λ[n + 2, 0] : SSet.{u}) ⟶ E) (j : Δ[1] ⟶ (Λ[n + 2, 0] : SSet.{u}))
    (hj : j ≫ Λ[n + 2, 0].ι = firstEdge n) (x : E _⦋0⦌) (he : j ≫ a = SSet.const x) :
    ∃ f : Δ[n + 2] ⟶ E, Λ[n + 2, 0].ι ≫ f = a := by
  obtain ⟨g, hl, hr⟩ := IdentityHorn.extend a j hj x he
  refine ⟨Subcomplex.lift _ (skip_finish n) ≫ g, ?_⟩
  ext ⟨⟨m⟩⟩ t
  rcases skip_start t with ⟨h, ht⟩ | ⟨h, ht⟩
  · have h₁ := ConcreteCategory.congr_hom (congr_app hl _) ⟨_, h⟩
    exact h₁.trans (congrArg (fun v => a.app _ v) (Subtype.ext ht))
  · have h₁ := ConcreteCategory.congr_hom (congr_app hr _) ⟨_, h⟩
    exact h₁.trans (congrArg (fun v => a.app _ v) (Subtype.ext ht))

end MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
