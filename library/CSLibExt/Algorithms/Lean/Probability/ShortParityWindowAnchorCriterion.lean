/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Direct anchors for short parity windows with zero biases -/

@[expose] public section
namespace ParityAnchors

/-- **Calibrated parity data on edges and wedges.**
For an irreflexive edge relation, each edge has two distinct sites and each wedge with
distinct endpoints has three distinct sites. For independent random signs the bias is the
signed mean, so the products of the biases at these sites are the mean observed parities.
The values may include zero. A rival bias must be
in the sign-mean range at every site.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies independent random
choices. The localized parity readings are local. Defined here. -/
def Fits {I : Type*} (E : I → I → Prop) (p q : I → ℚ) :=
  (∀ i,|q i|≤1) ∧ (∀ a b,E a b → q a*q b=p a*p b) ∧
    ∀ a b c,E a b → E b c → a≠c → q a*q b*q c=p a*p b*p c

/-- **Direct anchors are necessary on isolated live edges and free sites.**
The graph is simple and undirected. Call an edge live if its measured pair product
is nonzero, and a vertex lit if it belongs to such an edge. The proposed direct
measurements must separate every pair of admissible bias tables with the same
parity data. This holds exactly when every unlit site with no lit neighbor is
measured and at least one endpoint of every isolated live edge is measured. Other
components of live edges are already resolved by the wedge parities.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite random trials.
The necessary and sufficient anchor test is local. Proved here. -/
theorem separate {I : Type*} (E : I → I → Prop) (sym : ∀ {a b}, E a b → E b a)
    (irr : ∀ a, ¬ E a a) (p : I → ℚ) (norm : ∀ i, |p i| ≤ 1) (probe : I → Prop) :
    let L := fun i j => E i j ∧ p i≠0 ∧ p j≠0
    let lit := fun i => ∃ j,L i j
    let free := fun i => ¬lit i ∧ ∀ j,E i j → ¬lit j
    let solo := fun i j => L i j ∧ (∀ k,L i k → k=j) ∧ (∀ k,L j k → k=i)
    (∀ q r,Fits E p q → Fits E p r → (∀ i,probe i → q i=r i) → q=r) ↔
      (∀ i,free i → probe i) ∧ ∀ a b,solo a b → probe a ∨ probe b := by
  classical
  intro L lit free solo
  have rev {i j} (h : L i j) : L j i := ⟨sym h.1,h.2.2,h.2.1⟩
  have nz q (f : Fits E p q) i (m : lit i) : q i≠0 := by
    obtain ⟨j,h⟩ := m; have e := f.2.1 i j h.1; have z := mul_ne_zero h.2.1 h.2.2
    intro eq; rw [eq,zero_mul] at e; exact z e.symm
  have fill q (bnd : ∀ i,|q i|≤1) (prod : ∀ a b,E a b → q a*q b=p a*p b)
      (anchor : ∀ a b c,L a b → L b c → a≠c → q a=p a) : Fits E p q := by
    refine ⟨bnd,prod,?_⟩; intro a b c ab bc ac; by_cases h : p a*p b=0
    · rw [prod _ _ ab,h,zero_mul,zero_mul]
    by_cases k : p b*p c=0
    · rw [mul_assoc,mul_assoc,prod _ _ bc,k,mul_zero,mul_zero]
    have e := anchor a b c ⟨ab,left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
      ⟨bc,left_ne_zero_of_mul k,right_ne_zero_of_mul k⟩ ac
    rw [mul_assoc,mul_assoc,prod _ _ bc,e]
  constructor
  · intro all; constructor
    · intro t ft; by_contra no
      let q := fun (v : ℚ) i => if lit i then p i else if i=t then v else 0
      have build v (vn : |v|≤1) : Fits E p (q v) := by
        refine fill (q v) ?_ ?_ ?_
        · intro i; by_cases li : lit i
          · simpa [q,li] using norm i
          · by_cases it : i=t
            · subst i; simpa [q,ft.1] using vn
            · simp [q,li,it]
        · intro i j e; have ne : i≠j := fun ij => irr j (ij ▸ e)
          by_cases iL : lit i <;> by_cases jL : lit j
          · simp [q,iL,jL]
          · have z : p i*p j=0 := by
              by_contra h; exact jL ⟨i,rev ⟨e,left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩⟩
            have jt : j≠t := fun jt => ft.2 _ (jt ▸ sym e) iL; simp [q,iL,jL,jt,z]
          · have z : p i*p j=0 := by
              by_contra h; exact iL ⟨j,e,left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
            have it : i≠t := fun it => ft.2 _ (it ▸ e) jL; simp [q,iL,jL,it,z]
          · have z : p i*p j=0 := by
              by_contra h; exact iL ⟨j,e,left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩
            simp only [q,iL,jL,ite_false,z]
            by_cases it : i=t <;> by_cases jt : j=t <;>
              simp_all only [ite_true,ite_false,mul_zero,zero_mul]
        · intro a b c ab _ _; have al : lit a := ⟨b,ab⟩; simp [q,al]
      have eq := congrFun (all _ _ (build 0 (by norm_num)) (build 1 (by norm_num)) (by
        intro i pr; have ne : i≠t := fun eq => no (eq ▸ pr); simp [q,ne])) t
      have nt := ft.1; simp [q,nt] at eq
    · intro a b iso; by_contra! no
      let q := fun i => if i=a ∨ i=b then -p i else p i
      have both i j (e : L i j) : (i=a ∨ i=b) ↔ (j=a ∨ j=b) := by
        constructor <;> rintro (rfl|rfl)
        · exact Or.inr (iso.2.1 _ e)
        · exact Or.inl (iso.2.2 _ e)
        · exact Or.inr (iso.2.1 _ (rev e))
        · exact Or.inl (iso.2.2 _ (rev e))
      have ok : Fits E p q := by
        refine fill q ?_ ?_ ?_
        · intro i; by_cases m : i=a ∨ i=b <;> simpa [q,m] using norm i
        · intro i j e; by_cases z : p i*p j=0
          · dsimp [q]; split_ifs <;> simp [z]
          · have h := both i j ⟨e,left_ne_zero_of_mul z,right_ne_zero_of_mul z⟩
            by_cases hi : i=a ∨ i=b
            · simp [q,hi,h.mp hi]
            · have hj : ¬(j=a ∨ j=b) := fun m => hi (h.mpr m)
              simp [q,hi,hj]
        · intro i j k ij jk ik; have nt : ¬(i=a ∨ i=b) := by
            rintro (rfl|rfl)
            · obtain rfl := iso.2.1 _ ij; exact ik (iso.2.2 _ jk).symm
            · obtain rfl := iso.2.2 _ ij; exact ik (iso.2.1 _ jk).symm
          simp [q,nt]
      have eq := congrFun (all p q ⟨norm,fun _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩ ok (by
        intro i pr; have ne : ¬(i=a ∨ i=b) := by rintro (rfl|rfl) <;> tauto
        simp [q,ne])) a
      simp only [q,true_or,ite_true] at eq; exact iso.1.2.1 (by linarith)
  · rintro ⟨cover,edge⟩ q r fq fr agree
    have prod i j (e : E i j) := (fq.2.1 i j e).trans (fr.2.1 i j e).symm
    have across i j (e : L i j) (atI : q i=r i) : q j=r j := by
      have h := prod i j e.1; rw [←atI] at h; exact mul_left_cancel₀ (nz q fq i ⟨j,e⟩) h
    have wedge i j k (ij : L i j) (jk : L j k) (ne : i≠k) : q i=r i ∧ q j=r j := by
      have e := (fq.2.2 i j k ij.1 jk.1 ne).trans (fr.2.2 i j k ij.1 jk.1 ne).symm
      rw [mul_assoc,mul_assoc,←prod j k jk.1] at e
      have eq := mul_right_cancel₀ (mul_ne_zero (nz _ fq _ ⟨i,rev ij⟩) (nz _ fq _ ⟨j,rev jk⟩)) e
      exact ⟨eq,across _ _ ij eq⟩
    funext i; by_cases h : lit i
    · obtain ⟨j,ij⟩ := h; by_cases other : ∃ k,L i k ∧ k≠j
      · obtain ⟨k,ik,ne⟩ := other; exact (wedge k i j (rev ik) ij ne).2
      by_cases next : ∃ k,L j k ∧ i≠k
      · obtain ⟨k,jk,ne⟩ := next; exact (wedge i j k ij jk ne).1
      obtain pr|pr := edge i j ⟨ij,by grind,by grind⟩
      · exact agree _ pr
      · exact across _ _ (rev ij) (agree _ pr)
    · by_cases exposed : ∃ j,E i j ∧ lit j
      · obtain ⟨j,e,lj⟩ := exposed; have z : p i*p j=0 := by
          by_contra v; exact h ⟨j,e,left_ne_zero_of_mul v,right_ne_zero_of_mul v⟩
        exact ((mul_eq_zero.mp ((fq.2.1 _ _ e).trans z)).resolve_right (nz _ fq _ lj)).trans
          ((mul_eq_zero.mp ((fr.2.1 _ _ e).trans z)).resolve_right (nz _ fr _ lj)).symm
      exact agree _ (cover i ⟨h,by grind⟩)

end ParityAnchors
