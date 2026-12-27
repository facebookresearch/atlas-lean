/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Logic.Relation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SchoofLegendre
open Finset
/-- The prime of the computation: $73$ when `f` is true and $43$ when `f` is false. -/
public def p (f : Bool) := if f then 73 else 43
/-- Both values of `p` are prime. -/
public instance primeFact (f : Bool) : Fact (p f).Prime := ⟨by cases f <;> decide +kernel⟩
/-- The field $\mathbb F_p$ of integers modulo `p f`. -/
public abbrev K (f : Bool) := ZMod (p f)
/-- A Legendre parameter is admissible when it is neither $0$ nor $1$. -/
public def good (f : Bool) (x : K f) := x ≠ 0 ∧ x ≠ 1
private instance goodDec (f : Bool) (x : K f) : Decidable (good f x) := by
  unfold good; infer_instance
/-- The parameter change $\lambda \mapsto 1 - \lambda$. -/
public def flip (f : Bool) (x : K f) := 1 - x
/-- The parameter change $\lambda \mapsto \lambda^{-1}$ (with $0^{-1} = 0$ in the field). -/
public def inv (f : Bool) (x : K f) := x⁻¹
/-- The value $256(1 - \lambda + \lambda^2)^3 / (\lambda^2 (1 - \lambda)^2)$ in $\mathbb F_p$,
with division by zero giving zero. -/
public def j (f : Bool) (x : K f) := 256 * (1 - x + x ^ 2) ^ 3 / (x ^ 2 * (1 - x) ^ 2)
/-- One step of the parameter action: `y` is `flip f x` or `inv f x`. -/
public def step (f : Bool) (x y : K f) := y = flip f x ∨ y = inv f x
/-- The trace $p + 1 - \#E_t(\mathbb F_p)$ of $E_t : y^2 = x(x - 1)(x - t)$, computed as $p$ minus
the number of affine solutions $(x, y) \in \mathbb F_p^2$, the point at infinity accounting for
the $+1$. -/
public def trace (f : Bool) (t : K f) : ℤ :=
  (p f : ℤ) - ((univ : Finset (K f × K f)).filter
    (fun v => v.2 ^ 2 = v.1 * (v.1 - 1) * (v.1 - t))).card
private def sq43 : Array ℕ :=
  #[1,2,0,0,2,0,2,0,0,2,2,2,0,2,2,2,2,2,0,0,0,2,0,2,2,2,0,0,0,0,0,2,0,0,0,2,2,0,2,0,2,2,0]
private def vals43 : Array ℤ :=
  #[-1,1,0,-4,-4,-8,-4,8,4,4,-12,-4,8,-12,4,-4,-4,4,-8,-12,-4,4,0,-4,4,12,8,-4,4,4,-4,12,
    -8,4,12,-4,-4,-8,4,8,4,4,0]
private def tag43 : Array ℕ :=
  #[0,0,2,3,4,5,6,7,6,9,10,4,5,10,4,3,9,6,5,10,9,3,2,3,9,10,5,6,9,3,4,10,5,4,10,9,6,7,6,5,
    4,3,2]
private def sq73 : Array ℕ :=
  #[1,2,2,2,2,0,2,0,2,2,0,0,2,0,0,0,2,0,2,2,0,0,0,2,2,2,0,2,0,0,0,0,2,0,0,2,2,2,2,0,0,2,0,
    0,0,0,2,0,2,2,2,0,0,0,2,2,0,2,0,0,0,2,0,0,2,2,0,2,0,2,2,2,2]
private def vals73 : Array ℤ :=
  #[1,1,-6,-6,10,-6,-14,2,10,10,10,-2,2,-14,14,-2,10,-6,-6,10,2,-2,-10,2,10,-6,2,-14,-14,
    14,6,6,10,-6,-10,2,-6,-6,-6,2,-10,-6,10,6,6,14,-14,-14,2,-6,10,2,-10,-2,2,10,-6,-6,10,
    -2,14,-14,2,-2,10,10,10,2,-14,-6,10,-6,-6]
private def tag73 : Array ℕ :=
  #[0,0,2,3,4,5,6,7,8,9,8,11,7,6,14,15,16,17,5,4,11,7,8,11,4,3,15,14,14,6,5,17,16,17,16,
    15,3,2,3,15,16,17,16,17,5,6,14,14,15,3,4,11,8,7,11,4,5,17,16,15,14,6,7,11,8,9,8,7,6,5,
    4,3,2]
private def sq (f : Bool) (x : K f) := (if f then sq73 else sq43).getD x.val 0
/-- A precomputed integer for each parameter: the entry of index `x.val` of a fixed table for
`p f` (zero past its end). The main theorem proves that it equals `trace f x` for every `x`. -/
public def value (f : Bool) (x : K f) := (if f then vals73 else vals43).getD x.val 0
/-- A precomputed natural number for each parameter: the entry of index `x.val` of a fixed
table for `p f` (zero past its end). It is $0$ at $0$ and $1$; for admissible `x` the main theorem
proves that it is the smallest `y.val` over admissible `y` with `j f y = j f x`. -/
public def least (f : Bool) (x : K f) := (if f then tag73 else tag43).getD x.val 0
private lemma calcTrace (f : Bool) (t : K f) : trace f t = value f t := by
  have h (v : K f) : (univ.filter (fun y : K f => y ^ 2 = v)).card = sq f v :=
    (by decide +kernel : ∀ (f : Bool) (v : K f),
      (univ.filter (fun y : K f => y ^ 2 = v)).card = sq f v) f v
  have e : ((univ : Finset (K f × K f)).filter
      (fun v => v.2 ^ 2 = v.1 * (v.1 - 1) * (v.1 - t))).card =
      ∑ x : K f, (univ.filter (fun y : K f => y ^ 2 = x * (x - 1) * (x - t))).card := by
    simp_rw [card_filter]; rw [Fintype.sum_prod_type]
  unfold trace; rw [e]; simp_rw [h]
  exact (by decide +kernel : ∀ (f : Bool) (t : K f), (p f : ℤ) -
    (∑ x : K f, sq f (x * (x - 1) * (x - t)) : ℕ) = value f t) f t
private def six (f : Bool) (x : K f) : List (K f) :=
  [x, flip f x, inv f x, flip f (inv f x), inv f (flip f x), flip f (inv f (flip f x))]
private lemma path (f : Bool) (x y : K f) (h : y ∈ six f x) :
    Relation.ReflTransGen (step f) x y := by
  have F (z : K f) : step f z (flip f z) := Or.inl rfl
  have I (z : K f) : step f z (inv f z) := Or.inr rfl
  simp only [six, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .refl
  · exact .single (F _)
  · exact .single (I _)
  · exact (Relation.ReflTransGen.single (I _)).tail (F _)
  · exact (Relation.ReflTransGen.single (F _)).tail (I _)
  · exact ((Relation.ReflTransGen.single (F _)).tail (I _)).tail (F _)
private lemma orbit (f : Bool) (x y : K f) (hx : good f x) (hy : good f y) :
    Relation.ReflTransGen (step f) x y ↔ j f x = j f y := by
  constructor
  · intro q
    clear hy
    have g : good f y ∧ j f x = j f y := by
      induction q with
      | refl => exact ⟨hx, rfl⟩
      | tail _ e ih =>
        have H := (by decide +kernel : ∀ (f : Bool) (z : K f), good f z →
          (good f (flip f z) ∧ j f z = j f (flip f z)) ∧
          (good f (inv f z) ∧ j f z = j f (inv f z))) f _ ih.1
        rcases e with rfl | rfl
        · exact ⟨H.1.1, ih.2.trans H.1.2⟩
        · exact ⟨H.2.1, ih.2.trans H.2.2⟩
    exact g.2
  · intro eq; apply path
    exact (by decide +kernel : ∀ (f : Bool) (x y : K f), good f x → good f y →
      j f x = j f y → y ∈ six f x) f x y hx hy eq
/-- One table row, read in order as: least parameter of an orbit, its `j`-value (as a natural
number below `p`), a first trace value $l$, a second trace value $h$, the number of parameters in
the orbit with trace $l$, and the number with trace $h$ (zero when $h = l$). -/
public abbrev Entry := ℕ × ℕ × ℤ × ℤ × ℕ × ℕ
private def classes43 : List Entry :=
  [(2, 8, 0, 0, 3, 0),
   (3, 12, -4, 4, 3, 3),
   (4, 31, -4, 4, 3, 3),
   (5, 24, -8, 8, 3, 3),
   (6, 9, -4, 4, 3, 3),
   (7, 0, -8, 8, 1, 1),
   (9, 29, -4, 4, 3, 3),
   (10, 22, -12, 12, 3, 3)]
private def classes73 : List Entry :=
  [(2, 49, -6, -6, 3, 0),
   (3, 22, -6, -6, 6, 0),
   (4, 53, 10, 10, 6, 0),
   (5, 52, -6, 6, 4, 2),
   (6, 26, -14, 14, 4, 2),
   (7, 43, -2, 2, 2, 4),
   (8, 50, -10, 10, 2, 4),
   (9, 0, 10, 10, 2, 0),
   (11, 25, -2, 2, 2, 4),
   (14, 55, -14, 14, 4, 2),
   (15, 41, -2, 2, 2, 4),
   (16, 47, -10, 10, 2, 4),
   (17, 72, -6, 6, 4, 2)]
/-- The table of orbit rows for `p f`: eight rows for $43$ and thirteen for $73$. -/
public def classes (f : Bool) := if f then classes73 else classes43
/-- For a least parameter `r`, values `l` and `h`, and a function `t`, the pair: the number of
admissible `x` with `least f x = r` and `t x = l`, and the number of admissible `x` with
`least f x = r` and `t x = h`, the second count being zero when `h = l`. -/
public def multiplicities (f : Bool) (r : ℕ) (l h : ℤ) (t : K f → ℤ) : ℕ × ℕ :=
  ((univ.filter (fun x : K f => good f x ∧ least f x = r ∧ t x = l)).card,
   (univ.filter (fun x : K f => good f x ∧ least f x = r ∧ t x = h ∧ h ≠ l)).card)
end SchoofLegendre
open SchoofLegendre

/-- **Trace signs in the Legendre parameter orbits at 43 and 73.**
For $p=43,73$ and $\lambda\ne0,1$, let $t=p+1-\#E_\lambda(\mathbb F_p)$ for
$E_\lambda:y^2=x(x-1)(x-\lambda)$. The fibers of the invariant
$j=256(1-\lambda+\lambda^2)^3/[\lambda^2(1-\lambda)^2]$ are exactly the orbits under
$\lambda\mapsto1-\lambda$ and $\lambda\mapsto1/\lambda$. At 43 there are eight orbits:
the three parameters in the orbit of 2 have trace zero; in the other seven both signs are equally
frequent. At 73 there are thirteen orbits. Those with least parameters $2,3,4,9$ have constant
traces $-6,-6,10,10$; in the other nine the signs occur four times and twice. For each orbit the
result gives its least parameter, invariant, traces and both multiplicities. Schoof discusses
point counts and twists; these finite orbit and trace results are derived here.

Source: René Schoof, *Counting points on elliptic curves over finite fields*,
[introduction, p. 220; §3, pp. 224–225](https://reneschoof.github.io/ctg.pdf#page=6). -/
public theorem trace_signs_in_the_legendre_parameter_orbits_at_43_and_73 :
    (∀ (f : Bool) (x y : K f), good f x → good f y →
      (Relation.ReflTransGen (step f) x y ↔ j f x = j f y)) ∧
    (∀ (f : Bool) (x : K f), trace f x = value f x) ∧
    (∀ (f : Bool) (x : K f), good f x → least f x ≤ x.val ∧
      good f (least f x : K f) ∧ j f (least f x : K f) = j f x ∧
      ∀ y : K f, good f y → (least f x = least f y ↔ j f x = j f y)) ∧
    (classes false).length = 8 ∧ (classes true).length = 13 ∧
    (∀ (f : Bool) (x : K f), good f x → ∃ e ∈ classes f, e.1 = least f x ∧
      e.2.1 = (j f x).val ∧ (trace f x = e.2.2.1 ∨ trace f x = e.2.2.2.1)) ∧
    (∀ (f : Bool) (e : Entry), e ∈ classes f →
      multiplicities f e.1 e.2.2.1 e.2.2.2.1 (trace f) = e.2.2.2.2) := by
  refine ⟨orbit, calcTrace, by decide +kernel, rfl, rfl, ?_, ?_⟩
  · simp_rw [calcTrace]; intro f x hx
    have H : ∀ (g : Bool) (z : K g), good g z →
        (classes g).any (fun e => decide (e.1 = least g z ∧ e.2.1 = (j g z).val ∧
          (value g z = e.2.2.1 ∨ value g z = e.2.2.2.1))) = true := by decide +kernel
    simpa using (List.any_eq_true.mp (H f x hx))
  · intro f e he; have eq : trace f = value f := funext (calcTrace f); rw [eq]
    have H : ∀ f : Bool, (classes f).all (fun e => decide
      (multiplicities f e.1 e.2.2.1 e.2.2.2.1 (value f) = e.2.2.2.2)) = true := by decide +kernel
    simpa using (List.all_eq_true.mp (H f) e he)
end MetaMathlibExt
