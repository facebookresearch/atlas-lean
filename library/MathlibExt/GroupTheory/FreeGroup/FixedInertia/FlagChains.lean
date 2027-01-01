/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Abel

/-!
# Chains of ordered flags

A flag is a list of distinct vertices with every earlier vertex related to every
later one. The grading counts vertices, so the empty flag gives the augmentation.
For an antisymmetric relation, alternating deletion gives a boundary whose square
is zero. A prism shows that a cycle of flags of positive length has homologous
images under two vertex maps comparable on the vertices in its support.
-/

noncomputable section

namespace FreeGroup.FixedInertia

variable {P M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- For a function into an abelian group, its alternating sum over the lists
obtained by deleting a single entry, with a positive sign for deleting the first entry. -/
@[expose] public def faces (e : List P → M) : List P → M
  | [] => 0
  | x :: l => e l - faces (fun k => e (x :: k)) l

private theorem faces_sub (e f : List P → M) (l : List P) :
    faces (fun k => e k - f k) l = faces e l - faces f l := by
  induction l generalizing e f with
  | nil => simp [faces]
  | cons x l ih =>
    simp only [faces]
    rw [ih (fun k => e (x :: k)) (fun k => f (x :: k))]
    abel

private theorem faces_faces (e : List P → M) (l : List P) : faces (faces e) l = 0 := by
  induction l generalizing e with
  | nil => rfl
  | cons x l ih =>
    rw [faces]
    change faces e l - faces (fun k => e k - faces (fun t => e (x :: t)) k) l = 0
    rw [faces_sub e (faces (fun t => e (x :: t))), ih, sub_zero, sub_self]

/-- An additive homomorphism commutes with the alternating sum over deletions. -/
public theorem map_faces {F : Type} [FunLike F M N] [AddMonoidHomClass F M N]
    (u : F) (e : List P → M) (l : List P) :
    u (faces e l) = faces (fun t => u (e t)) l := by
  induction l generalizing e with
  | nil => exact map_zero u
  | cons x l ih => rw [faces, map_sub, ih, faces]

/-- The alternating sums over deletions agree when the functions agree on all sublists
one entry shorter. -/
public theorem faces_congr (e f : List P → M) (l : List P)
    (h : ∀ k, k.Sublist l → k.length + 1 = l.length → e k = f k) :
    faces e l = faces f l := by
  induction l generalizing e f with
  | nil => rfl
  | cons x l ih =>
    rw [faces, faces, h l (List.sublist_cons_self _ _) rfl]
    exact congrArg (_ - ·) (ih _ _ fun k hk hn => h _ (hk.cons_cons x) (by simp [hn]))

private theorem faces_zero (l : List P) : faces (fun _ => (0 : M)) l = 0 := by
  induction l <;> simp_all [faces]

private theorem faces_repeat (e : List P → M) (h : ∀ l, ¬l.Nodup → e l = 0)
    (a b : List P) (x : P) : faces e (a ++ x :: x :: b) = 0 := by
  induction a generalizing e with
  | nil =>
    change e (x :: b) - (e (x :: b) - faces (fun k => e (x :: x :: k)) b) = 0
    have hz : (fun k => e (x :: x :: k)) = fun _ => 0 := funext fun k => h _ (by simp)
    rw [hz, faces_zero, sub_zero, sub_self]
  | cons y a ih =>
    have hd : ¬(a ++ x :: x :: b).Nodup := by simp [List.nodup_append]
    rw [List.cons_append, faces, h _ hd, ih _ (fun k hk => h _ fun e => hk e.of_cons),
      sub_zero]

private theorem repeat_of_not_nodup {R : P → P → Prop} (ha : ∀ x y, R x y → R y x → x = y)
    (l : List P) (hr : l.Pairwise R) (hd : ¬l.Nodup) :
    ∃ a b x, l = a ++ x :: x :: b := by
  induction l with
  | nil => simp at hd
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp hr
    by_cases h : x ∈ l
    · cases l with
      | nil => simp at h
      | cons y t =>
        have he : x = y := by
          rcases List.mem_cons.mp h with he | he
          · exact he
          · exact ha x y (hx y (by simp)) ((List.pairwise_cons.mp hl).1 _ he)
        exact ⟨[], t, x, by simp [he]⟩
    · obtain ⟨a, b, y, hy⟩ := ih hl fun e => hd (List.nodup_cons.mpr ⟨h, e⟩)
      exact ⟨x :: a, b, y, by rw [hy, List.cons_append]⟩

/-- A list of `n` distinct vertices with every earlier vertex related to every later
one by `R`. -/
public abbrev Flag (R : P → P → Prop) (n : ℕ) :=
  {l : List P // l.length = n ∧ l.Pairwise R ∧ l.Nodup}

namespace Flag

variable (k : Type) [Field k] (R : P → P → Prop)

/-- The free module over a field on flags of length `n`. -/
public abbrev Chains (n : ℕ) := Flag R n →₀ k

/-- The basis chain on the given list if it is a flag of length `n`, zero otherwise. -/
@[expose] public def atom (n : ℕ) (l : List P) : Chains k R n := by
  classical
  exact if h : l.length = n ∧ l.Pairwise R ∧ l.Nodup then Finsupp.single ⟨l, h⟩ 1 else 0

/-- The boundary from flags of length `n + 1` to flags of length `n` is alternating deletion. -/
@[expose] public def boundary (n : ℕ) : Chains k R (n + 1) →ₗ[k] Chains k R n :=
  Finsupp.linearCombination k fun l => faces (atom k R n) l.val

/-- On a flag the normalized atom is the basis vector. -/
public theorem atom_val {n : ℕ} (x : Flag R n) : atom k R n x.val = Finsupp.single x 1 := by
  rw [atom, dite_eq_left x.property]

private theorem atom_repeat (n : ℕ) (l : List P) (hd : ¬l.Nodup) : atom k R n l = 0 := by
  simp [atom, hd]

/-- On a list of length `n + 1` with all earlier vertices related to later vertices
by an antisymmetric relation, the boundary of the atom is the alternating sum of
the atoms of its faces, even when the list contains repetitions. -/
public theorem boundary_atom (ha : ∀ x y, R x y → R y x → x = y)
    (n : ℕ) (l : List P) (hn : l.length = n + 1) (hr : l.Pairwise R) :
    boundary k R n (atom k R (n + 1) l) = faces (atom k R n) l := by
  by_cases hd : l.Nodup
  · rw [atom, dite_eq_left ⟨hn, hr, hd⟩, boundary, Finsupp.linearCombination_single, one_smul]
  · rw [atom_repeat _ _ _ _ hd, map_zero]
    obtain ⟨a, b, x, rfl⟩ := repeat_of_not_nodup ha l hr hd
    exact (faces_repeat _ (atom_repeat k R n) a b x).symm

/-- The boundary of a boundary vanishes for flags of an antisymmetric relation. -/
public theorem boundary_sq (ha : ∀ x y, R x y → R y x → x = y) (n : ℕ)
    (z : Chains k R (n + 2)) : boundary k R n (boundary k R (n + 1) z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single x c =>
    change boundary k R n (Finsupp.linearCombination k
      (fun l : Flag R (n + 2) => faces (atom k R (n + 1)) l.val) (Finsupp.single x c)) = 0
    rw [Finsupp.linearCombination_single, map_smul, map_faces]
    have hx := x.property.1
    have he := faces_congr (fun l => boundary k R n (atom k R (n + 1) l))
      (faces (atom k R n)) x.val fun l hl hn =>
        boundary_atom k R ha n l (by omega) (x.property.2.1.sublist hl)
    rw [he, faces_faces, smul_zero]

private def prism (f g : P → P) (e : List P → M) : List P → M
  | [] => 0
  | x :: l => e (f x :: g x :: l.map g) - prism f g (fun t => e (f x :: t)) l

private theorem prism_map (f g : P → P) {F : Type} [FunLike F M N] [AddMonoidHomClass F M N]
    (u : F) (e : List P → M) (l : List P) :
    u (prism f g e l) = prism f g (fun t => u (e t)) l := by
  induction l generalizing e with
  | nil => exact map_zero u
  | cons x l ih => rw [prism, map_sub, ih, prism]

private theorem prism_congr (f g : P → P) (e e' : List P → M) (l : List P)
    (h : ∀ a x b, l = a ++ x :: b →
      e (a.map f ++ f x :: g x :: b.map g) = e' (a.map f ++ f x :: g x :: b.map g)) :
    prism f g e l = prism f g e' l := by
  induction l generalizing e e' with
  | nil => rfl
  | cons x l ih =>
    rw [prism, prism]
    exact congrArg₂ (· - ·) (h [] x l rfl) (ih _ _ fun a y b he =>
      h (x :: a) y b (by rw [he, List.cons_append]))

private theorem prism_sub (f g : P → P) (e u : List P → M) (l : List P) :
    prism f g (fun t => e t - u t) l = prism f g e l - prism f g u l := by
  induction l generalizing e u with
  | nil => simp [prism]
  | cons x l ih =>
    simp only [prism]
    rw [ih (fun k => e (f x :: k)) (fun k => u (f x :: k))]
    abel

private theorem prism_faces (f g : P → P) (e : List P → M) (l : List P) :
    prism f g (faces e) l + faces (prism f g e) l = e (l.map g) - e (l.map f) := by
  induction l generalizing e with
  | nil => simp [faces, prism]
  | cons x l ih =>
    let u (k : List P) := e (f x :: k)
    have he : (fun k => faces e (f x :: k)) = fun k => e k - faces u k := rfl
    have hu : (fun k => prism f g e (x :: k)) =
        fun k => u (g x :: k.map g) - prism f g u k := rfl
    have hm : ∀ (v : List P → M), faces (fun k => v (k.map g)) l = faces v (l.map g) := by
      clear ih
      induction l with
      | nil => exact fun _ => rfl
      | cons y t ht =>
        intro v
        rw [faces, List.map_cons, faces]
        exact congrArg (_ - ·) (ht (fun k => v (g y :: k)))
    rw [prism, he, prism_sub]
    conv_lhs => rhs; rw [faces, hu, faces_sub]
    rw [faces, List.map_cons, List.map_cons]
    have h := hm (fun k => u (g x :: k))
    change e (g x :: l.map g) - faces u (g x :: l.map g) -
      (prism f g e l - prism f g (faces u) l) +
      (prism f g e l - (faces (fun k => u (g x :: k.map g)) l - faces (prism f g u) l)) =
      e (g x :: l.map g) - u (l.map f)
    rw [h, faces]
    have ht := eq_sub_iff_add_eq.mp (ih u)
    rw [← ht]
    abel

private theorem prism_valid {f g : P → P} {a b : List P} {x : P}
    (h : (a ++ x :: b).Pairwise (fun y z => R (f y) (f z) ∧ R (f y) (g z) ∧ R (g y) (g z)))
    (hx : R (f x) (g x)) :
    (a.map f ++ f x :: g x :: b.map g).Pairwise R := by
  obtain ⟨ha, hb, hc⟩ := List.pairwise_append.mp h
  obtain ⟨hd, he⟩ := List.pairwise_cons.mp hb
  refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (ha.imp fun e => e.1), ?_, ?_⟩
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_map.mpr (he.imp fun e => e.2.2)⟩⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact (hd z hz).2.1
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact (hd z hz).2.2
  · intro y hy z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_cons.mp hz with rfl | hz
    · exact (hc t ht x (by simp)).1
    rcases List.mem_cons.mp hz with rfl | hz
    · exact (hc t ht x (by simp)).2.1
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    exact (hc t ht w (by simp [hw])).2.1

/-- On the set `S`, the two maps are pointwise related, both preserve `R`, and
`R x y` implies `R (f x) (g y)`. -/
@[expose] public def Comparable (S : Set P) (f g : P → P) : Prop :=
  (∀ x ∈ S, R (f x) (g x)) ∧ ∀ x ∈ S, ∀ y ∈ S, R x y →
    R (f x) (f y) ∧ R (f x) (g y) ∧ R (g x) (g y)

private def push (n : ℕ) (f : P → P) : Chains k R n →ₗ[k] Chains k R n :=
  Finsupp.linearCombination k fun l => atom k R n (l.val.map f)

private def homotopy (n : ℕ) (f g : P → P) : Chains k R n →ₗ[k] Chains k R (n + 1) :=
  Finsupp.linearCombination k fun l => prism f g (atom k R (n + 1)) l.val

private theorem prism_boundary (ha : ∀ x y, R x y → R y x → x = y)
    {S : Set P} {f g : P → P} (h : Comparable R S f g)
    (n : ℕ) (z : Chains k R (n + 1)) (hz : ∀ t ∈ z.support, ∀ x ∈ t.val, x ∈ S) :
    boundary k R (n + 1) (homotopy k R (n + 1) f g z) +
      homotopy k R n f g (boundary k R n z) = push k R (n + 1) g z - push k R (n + 1) f z := by
  have he (t : Flag R (n + 1)) (ht : t ∈ z.support) :
      boundary k R (n + 1) (prism f g (atom k R (n + 2)) t.val) =
        prism f g (faces (atom k R (n + 1))) t.val := by
    rw [prism_map]
    apply prism_congr
    intro a x b h'
    have hp := t.property.2.1.imp_of_mem fun {u v} hu hv huv =>
      h.2 u (hz t ht _ hu) v (hz t ht _ hv) huv
    have hx := h.1 x (hz t ht x (by simp [h']))
    have hn := t.property.1
    rw [h'] at hp hn
    apply boundary_atom k R ha
    · simp only [List.length_append, List.length_cons, List.length_map] at hn ⊢
      omega
    · exact prism_valid R hp hx
  conv => enter [1]; rw [← z.sum_single, Finsupp.sum]
  conv => enter [2]; rw [← z.sum_single, Finsupp.sum]
  rw [map_sum, map_sum, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hu (l : List P) (hl : l.Sublist t.val) (hn : l.length + 1 = t.val.length) :
      homotopy k R n f g (atom k R n l) = prism f g (atom k R (n + 1)) l := by
    have hlen := t.property.1
    have hv : l.length = n ∧ l.Pairwise R ∧ l.Nodup :=
      ⟨by omega, t.property.2.1.sublist hl, t.property.2.2.sublist hl⟩
    rw [atom, dite_eq_left hv, homotopy, Finsupp.linearCombination_single, one_smul]
  have hm : homotopy k R n f g (faces (atom k R n) t.val) =
      faces (prism f g (atom k R (n + 1))) t.val := by
    rw [map_faces]
    exact faces_congr _ _ _ hu
  change boundary k R (n + 1)
      (Finsupp.linearCombination k (fun l : Flag R (n + 1) =>
        prism f g (atom k R (n + 2)) l.val) (Finsupp.single t (z t))) +
    homotopy k R n f g
      (Finsupp.linearCombination k (fun l : Flag R (n + 1) =>
        faces (atom k R n) l.val) (Finsupp.single t (z t))) = _
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    map_smul, map_smul, he t ht, hm, ← smul_add, prism_faces, smul_sub]
  simp only [push, Finsupp.linearCombination_single]

/-- Suppose that on each finite set the identity is connected to a constant map
by a finite zigzag of comparable vertex maps for an antisymmetric relation `R`.
In every length at least two, every cycle of flags over a field is a boundary. -/
public theorem exact_of_contraction (ha : ∀ x y, R x y → R y x → x = y)
    (hc : ∀ S : Finset P, ∃ y : P,
      Relation.EqvGen (Comparable R (S : Set P)) id (fun _ => y))
    (n : ℕ) (z : Chains k R (n + 2)) (hz : boundary k R (n + 1) z = 0) :
    ∃ y, boundary k R (n + 2) y = z := by
  classical
  let S := z.support.biUnion (fun t => t.val.toFinset)
  have hs (t) (ht : t ∈ z.support) (x) (hx : x ∈ t.val) : x ∈ S :=
    Finset.mem_biUnion.mpr ⟨t, ht, List.mem_toFinset.mpr hx⟩
  let D := LinearMap.range (boundary k R (n + 2))
  have hstep (f g : P → P) (h : Relation.EqvGen (Comparable R (S : Set P)) f g) :
      push k R (n + 2) g z - push k R (n + 2) f z ∈ D := by
    induction h with
    | rel f g h =>
      refine ⟨homotopy k R (n + 2) f g z, ?_⟩
      simpa only [hz, map_zero, add_zero] using prism_boundary k R ha h (n + 1) z hs
    | refl => simp
    | symm _ _ _ ih => exact D.neg_mem_iff.mp (by rw [neg_sub]; exact ih)
    | trans _ _ _ _ _ ih₁ ih₂ =>
      simpa only [sub_add_sub_cancel] using D.add_mem ih₂ ih₁
  have hi : push k R (n + 2) id = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro t c
    simp [push, atom_val]
  obtain ⟨u, hu⟩ := hc S
  have hf : push k R (n + 2) (fun _ => u) = 0 := by
    apply Finsupp.lhom_ext
    intro t c
    have ht := t.property.1
    have hd : ¬(t.val.map (fun _ => u)).Nodup := by
      match h : t.val with
      | [] => simp [h] at ht
      | [_] => simp [h] at ht
      | _ :: _ :: _ => simp
    simp only [push, Finsupp.linearCombination_single, atom_repeat k R _ _ hd,
      smul_zero, LinearMap.zero_apply]
  have he := hstep _ _ hu
  rw [hf, hi, LinearMap.zero_apply, LinearMap.id_apply, zero_sub] at he
  exact D.neg_mem_iff.mp he

end Flag

end FreeGroup.FixedInertia
