/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-! # Disjoint scattered return triples with a shared endpoint letter -/

@[expose] public section
namespace EchoPack

/-- **A packing uses distinct positions for both ends of every return triple.**
There are $n$ occurrences of the endpoint letter. In their original order, let $c_i$ count
middle letters strictly before endpoint occurrence $i$, using zero-based indices. A triple
uses a left endpoint $l$, a middle-letter index $b$ and a right endpoint $r$ precisely when
$c_l\le b < c_r$. All $2t$ endpoints must be distinct, also across the two roles, and the $t$
middle indices must be distinct. Characters of other types do not contribute to these counts.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered subsequence positions. The shared-endpoint packing is local. Defined here. -/
def packing (n t : ℕ) (c : ℕ → ℕ) := ∃ L R : Fin t → Fin n, ∃ B : Fin t → ℕ,
  Function.Injective (Sum.elim L R) ∧ Function.Injective B ∧ ∀ a, c (L a) ≤ B a ∧ B a < c (R a)

private def ready (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => c 0
  | a + 1 => max (ready c a + 1) (c (a + 1))

private theorem readyBound (c : ℕ → ℕ) (j z : ℕ)
    (h : ∀ i ≤ j, c i + (j - i) ≤ z) : ready c j ≤ z := by
  induction j generalizing z with
  | zero => simpa [ready] using h 0 le_rfl
  | succ j ih =>
    have up:=h (j + 1) le_rfl; have positive:=h 0 (by omega)
    have old:=ih (z - 1) (fun i hi => by have a:=h i (by omega); omega)
    simp only [ready,max_le_iff]; omega

private theorem strict (c : ℕ → ℕ) : StrictMono (ready c) := by
  apply strictMono_nat_of_lt_succ; intro i; simp [ready]

private theorem upper (n t : ℕ) (c : ℕ → ℕ) (order : Monotone c) (w : packing n t c) :
    2 * t ≤ n ∧ ∀ i j, i ≤ j → j < t → c i + (j + 1 - i) ≤ c (n - t + j) := by
  obtain ⟨L,R,B,dis,inj,ok⟩:=w
  have total:=Fintype.card_le_of_injective _ dis
  simp only [Fintype.card_sum,Fintype.card_fin] at total
  refine ⟨by omega,?_⟩; intro i j ij jt
  let Z:=n - t + j
  let lo:=c i; let hi:=c Z
  have bounds : lo ≤ hi := order (by dsimp [Z]; omega)
  let rank := fun a : Fin t => if B a < lo then (L a).val else if B a < hi then
      i + (B a - lo) else i + (hi - lo) + ((R a).val - Z - 1)
  have low a (e : B a < lo) : (L a).val < i := by
    by_contra! ge; have h:=order ge; have k:=(ok a).1; change c (L a).val ≤ B a at k; omega
  have high a (e : hi ≤ B a) : Z < (R a).val := by
    by_contra! le; have h:=order le; have k:=(ok a).2; change B a < c (R a).val at k; omega
  let K:=i + (hi - lo) + (n - Z - 1)
  have inK a : rank a < K := by
    dsimp only [rank,K]; split_ifs with a1 a2
    · have h:=low a a1; omega
    · omega
    · have h:=high a (by omega); have r:=(R a).isLt; omega
  let e:=fun a : Fin t => (⟨rank a,inK a⟩ : Fin K)
  have one : Function.Injective e := by
    intro a b equal; have val : rank a = rank b := congrArg Fin.val equal
    have lL : Function.Injective L :=
      fun x y eq => Sum.inl.inj (dis (a₁:=Sum.inl x) (a₂:=Sum.inl y) eq)
    have rR : Function.Injective R :=
      fun x y eq => Sum.inr.inj (dis (a₁:=Sum.inr x) (a₂:=Sum.inr y) eq)
    by_cases la : B a < lo <;> by_cases lb : B b < lo <;>
      by_cases ua : B a < hi <;> by_cases ub : B b < hi <;>
      simp only [rank,la,lb,ua,ub,↓reduceIte] at val <;>
      first | exact lL (Fin.ext val) | exact inj (by omega) |
        exact rR (Fin.ext (by have ra:=high a (by omega); have rb:=high b (by omega); omega)) |
        have h:=low a (by omega); omega | have h:=low b (by omega); omega
  have count:=Fintype.card_le_of_injective _ one; simp only [Fintype.card_fin] at count
  change t ≤ i + (hi - lo) + (n - Z - 1) at count; dsimp only [lo,hi,Z] at *; omega

/-- **Endpoint supply and middle-slot intervals decide return-triple packing.**
The finite word has two distinct designated letters. Count the middle occurrences before each
of its $n$ endpoint occurrences by the nondecreasing natural table $c$. To pack $t$ disjoint
copies, one must have at least $2t$ endpoints. For each consecutive interval $i$ through $j$
of the $t$ prospective slots, at least $j + 1 - i$ middle letters must occur from the $i$-th
endpoint up to the $(n - t + j)$-th endpoint. These bounds are sufficient simultaneously: the
first $t$ and the last $t$ endpoints can be used in their original order. No separation or
genericity of the counts is required, and $t = 0$ is allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies scattered subsequences. The repeated-endpoint obstruction is local. Proved here. -/
theorem complete (n t : ℕ) (c : ℕ → ℕ) (order : Monotone c) :
    packing n t c ↔ 2 * t ≤ n ∧ ∀ i j, i ≤ j → j < t → c i + (j + 1 - i) ≤ c (n - t + j) := by
  constructor
  · exact upper n t c order
  · rintro ⟨total,cuts⟩
    let L:=fun i : Fin t => (⟨i.val,by omega⟩ : Fin n)
    let R:=fun i : Fin t => (⟨n - t + i.val,by omega⟩ : Fin n)
    refine ⟨L,R,fun i => ready c i.val,?_,fun x y eq => Fin.ext ((strict c).injective eq),?_⟩
    · intro a b eq; cases a with
      | inl x => cases b with
                 | inl y => congr 1; exact Fin.ext (congrArg (fun k : Fin n => k.val) eq)
                 | inr y => have h:=congrArg (fun k : Fin n => k.val) eq
                            change x.val = n - t + y.val at h; omega
      | inr x => cases b with
                 | inl y => have h:=congrArg (fun k : Fin n => k.val) eq
                            change n - t + x.val = y.val at h; omega
                 | inr y => have h:=congrArg (fun k : Fin n => k.val) eq
                            change n - t + x.val = n - t + y.val at h
                            congr 1; exact Fin.ext (by omega)
    · intro a; change c a.val ≤ ready c a.val ∧ ready c a.val < c (n - t + a.val)
      constructor
      · cases a.val with | zero => rfl | succ j => exact le_max_right ..
      · have bound:=cuts a.val a.val le_rfl a.isLt
        have h:=readyBound c a.val (c (n - t + a.val) - 1) (fun i hi => by
          have k:=cuts i a.val hi a.isLt; omega)
        omega

/-- **A shared endpoint separates packing from positional hitting on five letters.**
In the five-position alternating word $ABABA$ there are three endpoint letters and two middle
letters. It packs one triple but cannot pack two. Deleting any one physical position still leaves
a complete scattered triple; deleting both middles destroys all triples. Thus a packing need not
match the smallest number of physical positions meeting every copy. Hits must
be actual letters, not cuts between them.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered subsequences. The strict physical hitting gap is local. Proved here. -/
theorem overlap :
    packing 3 1 id ∧ ¬packing 3 2 id ∧
    (∀ p : Fin 5, ∃ i j k : Fin 5, i < j ∧ j < k ∧ i.val%2 = 0 ∧ j.val%2 = 1 ∧ k.val%2 = 0 ∧
      p ≠ i ∧ p ≠ j ∧ p ≠ k) ∧
    ∀ i j k : Fin 5, i < j → j < k → i.val%2 = 0 → j.val%2 = 1 → k.val%2 = 0 → j = 1 ∨ j = 3 := by
  refine ⟨(complete _ _ _ monotone_id).mpr ⟨by decide,?_⟩,fun h => by
    have z:=(upper 3 2 id monotone_id h).1; omega,
    by decide,by decide⟩
  intro i j ij h; dsimp; omega

end EchoPack
