/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Sum
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

/-! # Reversible letters in an unbalanced one-step inventory -/

@[expose] public section
namespace LetterStock
open Finset

private abbrev Slots (I : Type*) (s k : ℕ) := (I × Fin s) ⊕ (I × Fin k)

private def compatible {I E : Type*} {s k : ℕ} (row dst : E → I) (e : E) : Slots I s k → Prop
  | .inl p => p.1 = row e
  | .inr p => p.1 = dst e

private theorem room {I E : Type*} [Finite I] [Fintype E] [DecidableEq I]
    (row dst : E → I) (s k : ℕ) :
    (∀ R C : Finset I, (univ.filter (fun e => row e ∈ R ∧ dst e ∈ C)).card ≤ R.card*s+C.card*k) ↔
    ∃ f : E → Slots I s k, Function.Injective f ∧ ∀ e, compatible row dst e (f e) := by
  classical
  let _ := Fintype.ofFinite I
  let box (R C : Finset I) := (R ×ˢ (univ : Finset (Fin s))).disjSum (C ×ˢ (univ : Finset (Fin k)))
  have cards R C : (box R C).card = R.card*s+C.card*k := by simp [box]
  constructor
  · intro rect; apply (Fintype.all_card_le_filter_rel_iff_exists_injective (compatible row dst)).mp
    intro A; have upper := rect (A.image row) (A.image dst)
    have small : A ⊆ univ.filter (fun e => row e ∈ A.image row ∧ dst e ∈ A.image dst) := by
      intro e he; exact mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ he,mem_image_of_mem _ he⟩
    have sub : box (A.image row) (A.image dst) ⊆
        univ.filter (fun b : Slots I s k => ∃ e ∈ A, compatible row dst e b) := by
      intro b hb; cases b with
      | inl p => obtain ⟨e,he,eq⟩:=mem_image.mp (mem_product.mp (inl_mem_disjSum.mp hb)).1
                 exact mem_filter.mpr ⟨mem_univ _,e,he,eq.symm⟩
      | inr p => obtain ⟨e,he,eq⟩:=mem_image.mp (mem_product.mp (inr_mem_disjSum.mp hb)).1
                 exact mem_filter.mpr ⟨mem_univ _,e,he,eq.symm⟩
    rw [←cards] at upper; exact (card_le_card small).trans (upper.trans (card_le_card sub))
  · rintro ⟨f,inj,good⟩ R C; rw [←cards]
    apply card_le_card_of_injOn f _ inj.injOn; intro e he
    obtain ⟨hr,hc⟩:=(mem_filter.mp he).2; have g:=good e
    cases v : f e with
    | inl p => rw [v] at g; exact inl_mem_disjSum.mpr (mem_product.mpr ⟨g ▸ hr,mem_univ _⟩)
    | inr p => rw [v] at g; exact inr_mem_disjSum.mpr (mem_product.mpr ⟨g ▸ hc,mem_univ _⟩)

private theorem firstCard {I : Type*} [DecidableEq I] [Fintype I] (n : ℕ) (i : I) :
    (univ.filter (fun p : I × Fin n => p.1 = i)).card = n := by
  have e : univ.filter (fun p : I × Fin n => p.1 = i) = {i} ×ˢ univ := by
    ext ⟨x,j⟩; simp [eq_comm]
  simp [e]

private theorem diffCard {E I : Type*} [DecidableEq E] [DecidableEq I] (S F : Finset E)
    (sub : F ⊆ S) (g : E → I) (i : I) :
    ((S \ F).filter (fun e => g e = i)).card = (S.filter (fun e => g e = i)).card -
      (F.filter (fun e => g e = i)).card := by
  have eq : (S \ F).filter (fun e => g e = i) =
      (S.filter (fun e => g e = i)) \ (F.filter (fun e => g e = i)) := by ext; simp; tauto
  rw [eq,card_sdiff_of_subset (filter_subset_filter _ sub)]

/-- **A letter layer chooses one unused occurrence at every state and permutes the destinations.**
An occurrence has a source and a destination. Any stock permits zero
layers. Each further layer chooses a ticket at every source, with the listed
destinations forming a permutation, then removes those tickets before the
remaining letters are chosen. Tickets left after the last layer need not be
used by a reversible letter.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic input letters. The reversible-substock relation is local. Defined here. -/
inductive Layers {I E : Type*} [Fintype I] [DecidableEq E] (row dst : E → I) :
    Finset E → ℕ → Prop where
  | zero (S : Finset E) : Layers row dst S 0
  | step {S k} (f : I → E) (p : Equiv.Perm I) (inStock : ∀ i, f i ∈ S)
      (fromRow : ∀ i, row (f i) = i) (toCol : ∀ i, dst (f i) = p i) :
      Layers row dst (S \ univ.image f) k → Layers row dst S (k+1)

private theorem slotsIn {E I : Type*} [Fintype I] [DecidableEq I] [DecidableEq E] (f : I → E)
    (g : E → I) (p : Equiv.Perm I) (h : ∀ i, g (f i) = p i) (i : I) :
    ((univ.image f).filter (fun e => g e = i)).card = 1 := by
  have eq : (univ.image f).filter (fun e => g e = i)={f (p.symm i)} := by
    ext e; simp only [mem_filter,mem_image,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨⟨a,rfl⟩,val⟩; rw [h] at val; exact congrArg f ((p.eq_symm_apply).mpr val)
    · rintro rfl; exact ⟨⟨_,rfl⟩,by simp [h]⟩
  simp [eq]

private theorem pooled {I E : Type*} [DecidableEq I] (g : E → I) (S : Finset E) (R : Finset I)
    (k : ℕ) (eq : ∀ i, (S.filter (fun e => g e = i)).card = k) :
    (S.filter (fun e => g e ∈ R)).card = R.card*k := by
  rw [←sum_card_fiberwise_eq_card_filter]; exact sum_const_nat (fun i _ => eq i)

private theorem color {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E] (row dst : E → I)
    (k : ℕ) (S : Finset E) (h : ∀ i, (S.filter (fun e => row e = i)).card = k)
    (j : ∀ i, (S.filter (fun e => dst e = i)).card = k) : Layers row dst S k := by
  classical
  induction k generalizing S with
  | zero => exact .zero _
  | succ k ih =>
    let edge := fun i c => ∃ e ∈ S, row e = i ∧ dst e = c
    obtain ⟨p,inj,hit⟩:=(Fintype.all_card_le_filter_rel_iff_exists_injective edge).mp (by
      intro A; let N:=univ.filter (fun c => ∃ i ∈ A, edge i c)
      have sub : S.filter (fun e => row e ∈ A) ⊆ S.filter (fun e => dst e ∈ N) := by
        intro e he; obtain ⟨hs,ha⟩:=mem_filter.mp he
        exact mem_filter.mpr ⟨hs,mem_filter.mpr ⟨mem_univ _,row e,ha,e,hs,rfl,rfl⟩⟩
      have le:=card_le_card sub
      rw [pooled row S A _ h,pooled dst S N _ j] at le
      exact Nat.le_of_mul_le_mul_right le (by omega))
    let P:=Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨inj,rfl⟩)
    choose f stock fromRow toCol using hit
    have sub : univ.image f ⊆ S := by rintro e he; obtain ⟨i,_,rfl⟩:=mem_image.mp he; exact stock i
    refine .step f P stock fromRow toCol (ih _ (fun i => ?_) (fun i => ?_))
    · rw [diffCard _ _ sub,h,slotsIn f row (Equiv.refl _) fromRow]; omega
    · rw [diffCard _ _ sub,j,slotsIn f dst P toCol]; omega

private theorem monoLayers {I E : Type*} [Fintype I] [DecidableEq E] {row dst : E → I} {S T k}
    (p : Layers row dst S k) (sub : S ⊆ T) : Layers row dst T k := by
  induction p generalizing T with
  | zero => exact .zero _
  | step f p hs r d _ ih =>
    exact .step f p (fun i => sub (hs i)) r d (ih (sdiff_subset_sdiff sub Subset.rfl))

private theorem imageCount {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E] {n : ℕ}
    (f : I × Fin n → E) (inj : Function.Injective f) (g : E → I) (good : ∀ p, g (f p) = p.1) (i) :
    ((univ.image f).filter (fun e => g e = i)).card = n := by
  rw [filter_image,card_image_of_injective _ inj]; simpa only [good] using firstCard n i

/-- **Every rectangular overload obstructs reversible letters, and their absence packs the stock.**
Each source has $s+k$ named occurrences, with arbitrary destinations in the
same finite state roster. A revealed destination need not have the same
incoming count as its source has outgoing occurrences. If each rectangle of
sources $R$ and destinations $C$ contains at most $s|R|+k|C|$ occurrences,
the stock supports $k$ common letters with permutation actions. Conversely
any way to assign each occurrence to a distinct leftover slot at its source
or a distinct reversible slot at its destination forces every rectangle
bound. The spare slots need not act injectively on destinations.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic transitions. The integral packing criterion for unbalanced stocks is
local. Proved here. -/
theorem packing {I : Type*} [Fintype I] [DecidableEq I] (s k : ℕ) (dst : I × Fin (s + k) → I) :
    let row := fun e : I × Fin (s + k) => e.1
    let alloc := fun (e : I × Fin (s + k)) (b : (I × Fin s) ⊕ (I × Fin k)) =>
      match b with | .inl p => p.1 = row e | .inr p => p.1 = dst e
    (∀ R C : Finset I, (univ.filter (fun e => row e ∈ R ∧ dst e ∈ C)).card ≤ R.card*s+C.card*k) ↔
      Layers row dst univ k ∧
      ∃ f : I × Fin (s + k) ≃ ((I × Fin s) ⊕ (I × Fin k)), ∀ e, alloc e (f e) := by
  classical
  intro row alloc; constructor
  · intro bound; obtain ⟨f,inj,ok⟩:=(room row dst s k).mp bound
    have eq : Fintype.card (I × Fin (s + k)) = Fintype.card (Slots I s k) := by
      simp [Slots,Nat.mul_add]
    let F:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩)
    let left:=fun p : I × Fin s => F.symm (.inl p)
    let right:=fun p : I × Fin k => F.symm (.inr p)
    have L (p : I × Fin s) : row (left p) = p.1 := by
      have z:=ok (left p); change compatible row dst (left p) (F (F.symm (.inl p))) at z
      rw [F.apply_symm_apply] at z; exact z.symm
    have R (p : I × Fin k) : dst (right p) = p.1 := by
      have z:=ok (right p); change compatible row dst (right p) (F (F.symm (.inr p))) at z
      rw [F.apply_symm_apply] at z; exact z.symm
    have complement : univ.image right = univ \ univ.image left := by
      ext e; simp only [mem_image,mem_univ,true_and,mem_sdiff]
      cases v : F e with
      | inl p => have h : left p = e := F.symm_apply_eq.mpr v.symm
                 constructor
                 · rintro ⟨q,hq⟩; have z:=F.symm.injective (hq.trans h.symm); cases z
                 · intro nz; exact (nz ⟨_,h⟩).elim
      | inr p => have h : right p = e := F.symm_apply_eq.mpr v.symm
                 constructor
                 · intro _ ⟨q,hq⟩; have z:=F.symm.injective (hq.trans h.symm); cases z
                 · intro _; exact ⟨_,h⟩
    have rr i : ((univ.image right).filter (fun e => row e = i)).card = k := by
      rw [complement,diffCard _ _ (subset_univ _),
        imageCount left (F.symm.injective.comp Sum.inl_injective) row L]
      change (univ.filter (fun p : I × Fin (s + k) => p.1 = i)).card-s = k; rw [firstCard]; omega
    have dd := imageCount right (F.symm.injective.comp Sum.inr_injective) dst R
    exact ⟨monoLayers (color row dst k _ rr dd) (subset_univ _),F,ok⟩
  · rintro ⟨_,F,ok⟩; exact (room row dst s k).mpr ⟨F,F.injective,ok⟩


private theorem fromLayers {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    {row dst : E → I} {S k} (layers : Layers row dst S k) (s : ℕ)
    (count : ∀ i, (S.filter (fun e => row e = i)).card = s + k) (R C : Finset I) :
    (S.filter (fun e => row e ∈ R ∧ dst e ∈ C)).card ≤ R.card*s+C.card*k := by
  induction layers with
  | zero S =>
    have sub : S.filter (fun e => row e ∈ R ∧ dst e ∈ C) ⊆ S.filter (fun e => row e ∈ R) :=
      fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.1⟩
    simpa [pooled row S R s count] using card_le_card sub
  | @step S k f p stock src dest _ ih =>
    let F:=univ.image f
    have sub : F ⊆ S := by rintro e he; obtain ⟨i,_,rfl⟩:=mem_image.mp he; exact stock i
    have rest (i : I) : ((S \ F).filter (fun e => row e = i)).card = s + k := by
      rw [diffCard _ _ sub,count,slotsIn f row (Equiv.refl _) src]; omega
    have old:=ih rest
    let P:=fun e => row e ∈ R ∧ dst e ∈ C
    have Csub : F.filter P ⊆ F.filter (fun e => dst e ∈ C) :=
      fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.2⟩
    have small:=card_le_card Csub
    rw [pooled dst F C 1 (slotsIn f dst p dest),Nat.mul_one] at small
    have eq : (S \ F).filter P=(S.filter P) \ (F.filter P) := by ext; simp; tauto
    change ((S \ F).filter P).card ≤ _ at old
    rw [eq,card_sdiff_of_subset (filter_subset_filter _ sub)] at old
    change (S.filter P).card ≤ _; rw [Nat.mul_succ]; omega

/-- **Rectangular counts decide exactly how many permutation letters an unbalanced stock can hold.**
At each of finitely many states the $s+k$ transition tickets have prescribed destinations but
may be assigned to common input letters independently in each row. Exactly
$k$ disjoint reversible layers can be selected if and only if every pair of
state sets $R,C$ contains at most $s|R|+k|C|$ tickets going from $R$ to $C$.
The remaining $s$ letters are unrestricted; they too can happen to be
reversible. No balance of incoming multiplicities is assumed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic letters. The exact subalphabet obstruction is local. Proved here. -/
theorem criterion {I : Type*} [Fintype I] [DecidableEq I] (s k : ℕ) (dst : I × Fin (s + k) → I) :
    Layers Prod.fst dst univ k ↔ ∀ R C : Finset I,
      (univ.filter (fun e => e.1 ∈ R ∧ dst e ∈ C)).card ≤ R.card*s+C.card*k := by
  constructor
  · intro p; exact fromLayers p s (firstCard _)
  · intro h; exact ((packing s k dst).mp h).1

/-- **One rectangle witnesses failure under priced destination changes.**
On a finite state roster, an adversary may redirect any set of tickets of total price at most $B$;
the source stays fixed. The letter assignment may be chosen after all new
destinations are known. A stock keeps $k$ reversible letters against every
such adversary exactly when no rectangle with a nonempty destination set
can exceed its capacity by importing affordable tickets from its source
rows. Each imported ticket initially lands outside the destination set.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic letters. The sharp priced redirection test is local. Proved here. -/
theorem repairs {I : Type*} [Fintype I] [DecidableEq I] (s k B : ℕ)
    (dst : I × Fin (s + k) → I) (cost : I × Fin (s + k) → ℕ) :
    (∀ T : Finset (I × Fin (s + k)), (∑ e ∈ T,cost e) ≤ B →
      ∀ d : I × Fin (s + k) → I, (∀ e, e ∉ T → d e=dst e) → Layers Prod.fst d univ k) ↔
    ∀ R C : Finset I, C.Nonempty → ∀ T : Finset (I × Fin (s + k)),
      (∀ e ∈ T, e.1 ∈ R ∧ dst e ∉ C) → (∑ e ∈ T,cost e) ≤ B →
      (univ.filter (fun e => e.1 ∈ R ∧ dst e ∈ C)).card+T.card ≤ R.card*s+C.card*k := by
  classical
  constructor
  · intro robust R C live T valid cheap; obtain ⟨c,hc⟩:=live
    let d:=fun e => if e ∈ T then c else dst e
    have fit:=robust T cheap d (fun e ne => by simp [d,ne])
    have lim:=(criterion s k d).mp fit R C
    let A:=univ.filter (fun e => e.1 ∈ R ∧ dst e ∈ C)
    have dj : Disjoint A T :=
      disjoint_left.mpr (fun e he ht => (valid e ht).2 (mem_filter.mp he).2.2)
    have eq : univ.filter (fun e => e.1 ∈ R ∧ d e ∈ C)=A ∪ T := by
      ext e; by_cases ht : e ∈ T
      · simp [ht,d,(valid e ht).1,hc]
      · simp [ht,d,A]
    rw [eq,card_union_of_disjoint dj] at lim; exact lim
  · intro bound T cheap d fix; apply (criterion s k d).mpr
    intro R C; by_cases empty : C=∅
    · simp [empty]
    obtain ⟨c,hc⟩:=nonempty_iff_ne_empty.mpr empty
    let V:=T.filter (fun e => e.1 ∈ R ∧ dst e ∉ C)
    have sub : V ⊆ T := filter_subset ..
    have price : (∑ e ∈ V,cost e) ≤ B :=
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans cheap
    have lim:=bound R C ⟨c,hc⟩ V (fun _ e => (mem_filter.mp e).2) price
    let A:=univ.filter (fun e => e.1 ∈ R ∧ dst e ∈ C)
    have hit : univ.filter (fun e => e.1 ∈ R ∧ d e ∈ C) ⊆ A ∪ V := by
      intro e he; obtain ⟨r,h⟩:=(mem_filter.mp he).2; by_cases t : dst e ∈ C
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,r,t⟩)
      · have change : e ∈ T := by by_contra ne; rw [fix e ne] at h; exact t h
        exact mem_union_right _ (mem_filter.mpr ⟨change,r,t⟩)
    exact (card_le_card hit).trans ((card_union_le ..).trans lim)

end LetterStock
