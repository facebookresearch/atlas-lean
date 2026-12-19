/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Complexity.MaxCut

open Finset
open scoped BigOperators

private abbrev Edge (V : Type*) := V × V
private def countCut {V : Type*} (x : V → Bool) (E : List (Edge V)) :=
  E.countP fun e => x e.1 != x e.2
private lemma repeat_list {A : Type*} (s : List A) (w : A → Bool) (a : ℕ) :
    ((List.replicate a s).flatten.countP w) = a * s.countP w ∧
    (List.replicate a s).flatten.length = a*s.length := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ,List.flatten_cons,ih,Nat.succ_mul,Nat.add_comm]
private abbrev Vert (h : ℕ) := Bool × Fin h
private noncomputable def clique (h : ℕ) := (univ : Finset (Vert h)).offDiag.toList
private lemma clique_size h : (clique h).length = 2*h*(2*h-1) := by
  classical
  simp [clique,offDiag_card,Vert,Nat.mul_sub,Nat.mul_comm,Nat.mul_assoc]
private lemma clique_cut {h} (x : Vert h → Bool) : countCut x (clique h) =
    2*(univ.filter fun v => x v = true).card*(univ.filter fun v => x v = false).card := by
  classical
  let A := univ.filter fun v => x v = true; let B := univ.filter fun v => x v = false
  have eq : (univ.offDiag.filter (fun e : Vert h × Vert h => (x e.1 != x e.2) = true)) =
      (A ×ˢ B) ∪ (B ×ˢ A) := by
    ext ⟨u,v⟩; by_cases same : u=v
    · subst v; cases e : x u <;> simp [A,B,e]
    · cases e : x u <;> cases f : x v <;> simp [A,B,e,f,same]
  have dis : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    rw [disjoint_left]; intro e ha hb; have a := (mem_filter.mp (mem_product.mp ha).1).2
    have b := (mem_filter.mp (mem_product.mp hb).1).2; simp_all
  have cnt := (nodup_toList (univ.offDiag : Finset (Vert h × Vert h))).card_eq_countP
    (P := fun e => (x e.1 != x e.2) = true)
  have bit (a : Bool) : decide (a = true) = a := by cases a <;> rfl
  simp only [toList_toFinset,bit] at cnt
  change _ = _ at cnt; rw [countCut,clique, ← cnt]
  rw [eq,card_union_of_disjoint dis,card_product,card_product]; dsimp [A,B]; ring
private lemma max_clique h : (∀ x : Vert h → Bool, countCut x (clique h) ≤ 2*h*h) ∧
    countCut Prod.fst (clique h) = 2*h*h := by
  classical
  constructor
  · intro x; let A := univ.filter fun v => x v = true; let B := univ.filter fun v => x v = false
    have eq : B = Aᶜ := by ext; simp [A,B]
    have ab : B.card + A.card = 2*h := by rw [eq,card_compl_add_card]; simp [Vert]
    rw [clique_cut]; change 2*A.card*B.card ≤ 2*h*h
    zify at ab ⊢; nlinarith [sq_nonneg ((A.card:ℤ)-B.card)]
  · rw [clique_cut]; have count (b : Bool) : (univ.filter fun v : Vert h => v.1 = b).card = h := by
      rw [show (univ.filter fun v : Vert h => v.1 = b) =
          ({b} : Finset Bool) ×ˢ (univ : Finset (Fin h)) by
        ext ⟨u,v⟩; simp only [mem_filter,mem_univ,true_and,mem_product,mem_singleton,and_true],
        card_product]; simp
    rw [count,count]

/-- **Padding a cut problem to a fixed satisfaction fraction.**
Fix natural numbers $p<q<2p$. For any finite list of loopless edges on an arbitrary vertex
set, let $m$ be its length and let $k\le m$ be the requested number of cut edges. A cut
assigns a bit to each vertex and counts edges with differently labeled endpoints, including
multiplicity. There is a loopless padded list, using the old vertices and $2(p+1)+2$ fresh
vertices, on which a cut reaches the fixed fraction $p/q$ exactly when the old instance
admits a cut of size at least $k$. Fractions are compared by cross multiplication, including
for empty lists. The padded edge count is bounded by a constant depending only on $p,q$
times $m$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §7.3, Theorem 7.34, p. 189; instance conventions in Definition 7.24 and
Remark 7.25, p. 185.
For each fixed $\beta$ with $1/2<\beta<1$, Theorem 7.34 states the hardness of
$(\beta,\beta)$-approximating Max-Cut. The padding equivalence and its edge-count bound are proved
here, not stated in that theorem. No standalone hardness result or complexity-class separation is
claimed. -/
theorem max_cut_threshold_padding {V : Type*} (p q : ℕ) (lo : q < 2 * p) (hi : p < q)
    (E : List (V × V)) (loopless : ∀ e ∈ E, e.1 ≠ e.2) (k : ℕ) (hk : k ≤ E.length) :
    let h := p+1
    let M := 2*h*(2*h-1)
    let D := p*M-q*(2*h*h)
    let R := (q-p)*D
    ∃ T : List ((V ⊕ Bool ⊕ (Bool × Fin h)) × (V ⊕ Bool ⊕ (Bool × Fin h))),
      (∀ e ∈ T, e.1 ≠ e.2) ∧ T.length ≤ (R+D*p+(q-p)*q*M)*E.length ∧
      ((∃ x : V ⊕ Bool ⊕ (Bool × Fin h) → Bool,
        p*T.length ≤ q*(T.countP (fun e => x e.1 != x e.2))) ↔
        ∃ x : V → Bool, k ≤ E.countP (fun e => x e.1 != x e.2)) := by
  classical
  intro h M D R; let C := 2*h*h; let m := E.length
  have pp : 0 < p := by omega
  have dg : q*C < p*M := by
    dsimp [C,M]; have gap : q+1 ≤ 2*p := by omega
    have twice : 2*h-1+1 = 2*h := by dsimp [h]; omega
    have first : q*h+1 ≤ p*(2*h-1) := by
      have hh := Nat.mul_le_mul_right h gap
      have hp := congrArg (p*·) twice
      have hval : h = p+1 := rfl
      nlinarith only [hh,hp,hval]
    have hh := Nat.mul_le_mul_left (2*h) first
    nlinarith only [hh,show h = p+1 from rfl]
  have Dpos : 0 < D := Nat.sub_pos_of_lt dg
  have diff : q*C+D = p*M := by dsimp [D,C] at *; omega
  have sub : q-p+p=q := Nat.sub_add_cancel hi.le
  have rp : 0 < R := Nat.mul_pos (Nat.sub_pos_of_lt hi) Dpos
  let old : V → V ⊕ Bool ⊕ Vert h := Sum.inl
  let new : Bool → V ⊕ Bool ⊕ Vert h := Sum.inr ∘ Sum.inl
  let cl : Vert h → V ⊕ Bool ⊕ Vert h := Sum.inr ∘ Sum.inr
  let cat (a : ℕ) (s : List ((V ⊕ Bool ⊕ Vert h) × (V ⊕ Bool ⊕ Vert h))) :=
    (List.replicate a s).flatten
  let U := D*p*m; let N := (q-p)*q*k
  let T := cat R (E.map (Prod.map old old)) ++ List.replicate U (new false,new true) ++
    cat N ((clique h).map (Prod.map cl cl))
  have len : T.length = R*m+U+N*M := by
    simp [T,cat,(repeat_list _ (fun _ => true) _).2,clique_size,M,m,Nat.add_assoc]
  have cut (x) : countCut x T = R*countCut (x ∘ old) E +
      (if x (new false) != x (new true) then U else 0) +
      N*countCut (x ∘ cl) (clique h) := by
    simp [countCut,T,cat,(repeat_list _ _ _).1,List.countP_map,Function.comp_def,
      List.countP_replicate,Nat.add_assoc]
  refine ⟨T,?_,?_,?_⟩
  · intro e mem; simp only [T,List.mem_append] at mem
    have uncat {t : ℕ} {l} (meme : e ∈ cat t l) : e ∈ l := by
      obtain ⟨v,hv,he⟩ := List.mem_flatten.mp meme
      exact (List.mem_replicate.mp hv).2 ▸ he
    rcases mem with (he | he) | he
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (uncat he)
      exact fun eq => loopless v hv (Sum.inl.inj eq)
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp he; simp [new]
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (uncat he)
      have ne : v.1 ≠ v.2 := (mem_offDiag.mp (by simpa only [clique,mem_toList] using hv)).2.2
      exact fun eq => ne (Sum.inr.inj (Sum.inr.inj eq))
  · rw [len]; dsimp [N,U,m]; nlinarith [Nat.mul_le_mul_left ((q-p)*q*M) hk]
  · have slack (a : ℕ) : p*(R*m+U+N*M) ≤ q*(R*a+U+N*C) ↔ k ≤ a := by
      zify at diff sub rp ⊢; push_cast [Nat.cast_sub hi.le] at *
      have key : (q:ℤ)*(R*a+U+N*C) - p*(R*m+U+N*M) = R*q*(a-k) := by
        dsimp [R,N,U]; push_cast [Nat.cast_sub hi.le]; linear_combination ((q:ℤ)-p)*q*k*diff
      have qp : 0 < (q:ℤ) := by exact_mod_cast (pp.trans hi)
      constructor <;> intro hyp
      · by_contra! bad; nlinarith [mul_neg_of_pos_of_neg (mul_pos rp qp) (sub_neg.mpr bad)]
      · nlinarith [mul_nonneg (mul_pos rp qp).le (sub_nonneg.mpr hyp)]
    constructor
    · rintro ⟨x,hx⟩; refine ⟨x ∘ old,(slack _).mp ?_⟩
      change p*T.length ≤ q*countCut x T at hx; rw [len,cut] at hx
      apply hx.trans; apply Nat.mul_le_mul_left; apply Nat.add_le_add
      · apply Nat.add_le_add_left; split <;> simp
      · exact Nat.mul_le_mul_left N ((max_clique h).1 _)
    · rintro ⟨x,hx⟩; let y : V ⊕ Bool ⊕ Vert h → Bool := Sum.elim x (Sum.elim id Prod.fst)
      refine ⟨y,?_⟩; change p*T.length ≤ q*countCut y T; rw [len,cut]
      change p*(R*m+U+N*M) ≤ q*(R*countCut x E+U+N*countCut Prod.fst (clique h))
      rw [(max_clique h).2]; exact (slack _).mpr hx

end MathlibExt.Complexity.MaxCut
