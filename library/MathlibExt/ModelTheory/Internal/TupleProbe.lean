/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.PaletteTraces

/-! # Simultaneous probes for tuples in free groups -/

@[expose] public section

namespace Palette.Internal
open FirstOrder Language Merz
attribute [local instance] groupLanguageStructure
variable {r n m M : ℕ} {ι β : Type} {u : ι → C}

/-- For any list of at most `M` products, some map that respects them, fixes `1` and the covered
elements and sends no other element to `1` takes `x` to `y`. -/
def Reach (M : ℕ) (u : ι → C) (x y : Fin m → F r) : Prop :=
  ∀ S : List (F r × F r), S.length ≤ M → ∃ L : F r → F r, L 1 = 1 ∧
    (∀ a, a ≠ 1 → L a ≠ 1) ∧ (∀ q ∈ S, Resp L q) ∧ (∀ a, Covers u a → L a = a) ∧ L ∘ x = y

private lemma Reach.refl (M : ℕ) (u : ι → C) (x : Fin m → F r) : Reach M u x x := by
  exact fun _ _ => ⟨id, rfl, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

private lemma Reach.trans {x y z : Fin m → F r} (h : Reach M u x y) (h' : Reach M u y z) :
    Reach M u x z := by
  intro S hS
  obtain ⟨f,hf,hn,hp,hfix,he⟩ := h S hS
  obtain ⟨g,hg,hn',hp',hfix',he'⟩ := h' (S.map (Prod.map f f)) (by simpa)
  refine ⟨g ∘ f, by simp [hf,hg], fun a ha => hn' _ (hn _ ha), ?_, ?_, ?_⟩
  · intro q hq
    have e := hp' _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
    unfold Resp at *
    simp only [Function.comp_apply, hp q hq]
    exact e
  · intro a ha; simp [hfix a ha,hfix' a ha]
  · rw [Function.comp_assoc,he,he']

/-- The total width of a tuple. -/
noncomputable def cost (x : Fin m → F r) := ∑ i, size (x i)

/-- The tuple `x` is minimal: no tuple of smaller total width reaches it. -/
def Rigid (M : ℕ) (u : ι → C) (x : Fin m → F r) : Prop :=
  ∀ y, Reach M u y x → cost x ≤ cost y

private lemma min_reach (M : ℕ) (u : ι → C) (x : Fin m → F r) :
    ∃ y, Reach M u y x ∧ Rigid M u y := by
  classical
  have exists_cost : ∃ k, ∃ y, Reach M u y x ∧ cost y = k := ⟨_, x, Reach.refl _ _ _, rfl⟩
  obtain ⟨y, hy, he⟩ := Nat.find_spec exists_cost
  refine ⟨y,hy,fun z hz => ?_⟩
  rw [he]; exact Nat.find_min' exists_cost ⟨z,hz.trans hy,rfl⟩

private lemma rigid_coordinate (hr : 2 ≤ r) (M m b : ℕ) (ι : Type) [Finite ι] :
    ∃ k : ℕ, ∀ (u : ι → C) (x : Fin m → F r), Rigid M u x → ∀ i,
      (∀ j, j ≠ i → size (x j) ≤ b) → size (x i) ≤ k := by
  classical
  let I := ι ⊕ (Fin m × Fin b)
  let _ := Fintype.ofFinite ι
  obtain ⟨k,hk⟩ := probe hr M I
  refine ⟨max k (Fintype.card (I ⊕ Fin k)), fun u x hx i hsmall => ?_⟩
  let a := fun j : Fin m => if j = i then (1 : F r) else x j
  have ha : ∀ j, size (a j) ≤ b := by
    intro j; unfold a; split
    · simp [size,width]
    · exact hsmall _ ‹_›
  choose z hz using fun j => small_covers u (ha j)
  let d : I → C := Sum.elim u (fun p => z p.1 p.2)
  have hcover : ∀ j, j ≠ i → Covers d (x j) := by
    intro j hji
    have h := hz j
    rw [show a j = x j from ite_eq_right hji] at h
    obtain ⟨l,hl,he⟩ := h
    rw [← he]
    apply cover_of_mem
    rw [syl_ev _ _ hl]
    intro p hp
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
    rcases t with ⟨q,t | t⟩
    · exact ⟨.inl t,rfl⟩
    · exact ⟨.inr (j,t),rfl⟩
  obtain ⟨w,zw,hw,H⟩ := hk d
  by_cases hle : size (x i) ≤ k
  · exact hle.trans (le_max_left _ _)
  let y := Function.update x i w
  have reach : Reach M u y x := by
    intro S hS
    obtain ⟨L,h1,hn,hp,hfix,he⟩ := H S hS _ (not_le.mp hle)
    refine ⟨L,h1,hn,hp,?_,?_⟩
    · rintro t ⟨l,hl,rfl⟩
      apply hfix
      apply cover_of_mem
      rw [syl_ev _ _ hl]
      intro p hp
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
      exact ⟨.inl t.2,rfl⟩
    · funext j
      by_cases e : j = i
      · subst j; simp [y,he]
      · simpa only [y, Function.comp_apply, Function.update_of_ne e] using hfix _ (hcover j e)
  have hcost := hx y reach
  unfold cost at hcost
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => size (y j)) (Finset.mem_univ i)] at hcost
  have e : ∑ j ∈ Finset.univ.erase i, size (y j) = ∑ j ∈ Finset.univ.erase i, size (x j) := by
    apply Finset.sum_congr rfl
    intro j hj; rw [show y j = x j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  rw [e,show y i = w from Function.update_self _ _ _] at hcost
  exact (Nat.le_of_add_le_add_right hcost).trans ((size_cover hw).trans (le_max_right _ _))

/-- For each number `M` of products and each finite set of names, the coordinates of minimal
`m`-tuples have bounded width. -/
def RigidBound (r m : ℕ) : Prop := ∀ (M : ℕ) (ι : Type) [Finite ι],
  ∃ k : ℕ, ∀ (u : ι → C) (x : Fin m → F r), Rigid M u x → ∀ i, size (x i) ≤ k

/-- For each number `M` of products and each finite set of names, one of any two coordinates of a
minimal `m`-tuple has bounded width. -/
def PairBound (r m : ℕ) : Prop := ∀ (M : ℕ) (ι : Type) [Finite ι],
  ∃ b : ℕ, ∀ (u : ι → C) (x : Fin m → F r), Rigid M u x →
    ∀ i j, i ≠ j → size (x i) ≤ b ∨ size (x j) ≤ b

lemma rigid_bound (hr : 2 ≤ r) (h : PairBound r m) : RigidBound r m := by
  intro M ι _
  obtain ⟨b,hb⟩ := h M ι
  obtain ⟨k,hk⟩ := rigid_coordinate hr M m b ι
  refine ⟨max b k,fun u x hx i => ?_⟩
  by_cases hi : size (x i) ≤ b
  · exact hi.trans (le_max_left _ _)
  exact (hk u x hx i (fun j hj => (hb u x hx i j hj.symm).resolve_left hi)).trans
    (le_max_right _ _)

/-- The formula `φ` with universal quantifiers on its last `m` variables. -/
def closeBlock {n : ℕ} : ∀ m : ℕ, groupLanguage.BoundedFormula β (n + m) →
    groupLanguage.BoundedFormula β n
  | 0, φ => φ
  | m + 1, φ => closeBlock m φ.all

lemma realize_closeBlock (φ : groupLanguage.BoundedFormula β (n + m)) (p : β → F r)
    (v : Fin n → F r) : (closeBlock m φ).Realize p v ↔
      ∀ z : Fin m → F r, φ.Realize p (Fin.append v z) := by
  induction m with
  | zero =>
    have h : ∀ z : Fin 0 → F r, Fin.append v z = v := by
      intro z; funext i; exact Fin.append_left v z i
    simp [closeBlock,h]
  | succ m ih =>
    rw [closeBlock, ih]
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h z
      have hz := h (Fin.init z) (z (Fin.last m))
      rwa [← Fin.append_snoc, Fin.snoc_init_self] at hz
    · intro h z a
      rw [← Fin.append_snoc]; exact h _

lemma short_block_of_bound {φ : groupLanguage.BoundedFormula β (n + 1 + m)}
    (h : Certificate r φ) (hb : RigidBound r (m + 1)) : Short r (closeBlock (n := n + 1) m φ) := by
  intro ι _
  obtain ⟨M,hM⟩ := h
  obtain ⟨k,hk⟩ := hb M ι
  refine ⟨k, fun u p v hp hv hn => ?_⟩
  rw [BoundedFormula.realize_all] at hn
  obtain ⟨y,hy⟩ := not_forall.mp hn
  rw [realize_closeBlock] at hy
  obtain ⟨z,hz⟩ := not_forall.mp hy
  let t : Fin (m + 1) → F r := Fin.snoc z y
  obtain ⟨a,ha,hr⟩ := min_reach M u t
  obtain ⟨d,hd⟩ := small_covers u (hk u a hr (Fin.last m))
  refine ⟨_,d,hd,fun h' => hz ?_⟩
  have hφ := (realize_closeBlock _ _ _).mp h' (Fin.init a)
  obtain ⟨S,hS,hs⟩ := hM _ _ hφ
  obtain ⟨L,h1,hn,hp',hf,he⟩ := ha _ hS
  have hL := hs L h1 hn hp'
  have e : L ∘ Fin.append (Fin.snoc v (a (Fin.last m))) (Fin.init a) =
      Fin.append (Fin.snoc v y) z := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Function.comp_apply,Fin.append_left,Fin.append_left]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa [t] using congrFun he (Fin.last m)
      · simpa using hf _ (hv k)
    · rw [Function.comp_apply,Fin.append_right,Fin.append_right]
      simpa [t,Fin.init] using congrFun he j.castSucc
  rwa [e, show L ∘ p = p from funext fun i => hf _ (hp i)] at hL

lemma rigid_one (hr : 2 ≤ r) : RigidBound r 1 := by
  apply rigid_bound hr
  intro M ι _
  exact ⟨0,fun _ _ _ i j h => False.elim (h (Subsingleton.elim i j))⟩

end Palette.Internal
