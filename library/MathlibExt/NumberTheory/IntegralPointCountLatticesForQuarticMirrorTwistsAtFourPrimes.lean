/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Integral point counts for quartic mirror twists
-/
namespace QuarticMirrorTwistLattices
variable {m n l : ℕ}
open Finset Matrix
private abbrev Vec (n : ℕ) :=
  Fin n → ℤ

private abbrev Row (n : ℕ) :=
  List (Fin n × ℤ)

private abbrev Lin (m n : ℕ) :=
  Fin m → Row n

private def value (x : Vec n) : Row n → ℤ
  | [] => 0
  | (j, c) :: t => c * x j + value x t

private def insert (j : Fin n) (v : ℤ) : Row n → Row n
  | [] => if v = 0 then [] else [(j, v)]
  | (k, c) :: t =>
    if j < k then if v = 0 then (k, c) :: t else (j, v) :: (k, c) :: t
    else
      if j = k then if v + c = 0 then t else (k, v + c) :: t else (k, c) :: insert j v t

private lemma valueInsert (x : Vec n) (j : Fin n) (v : ℤ) (t : Row n) :
    value x (insert j v t) = v * x j + value x t := by
  induction t with
  | nil => by_cases h : v = 0 <;> simp [insert, value, h]
  | cons z t ih =>
    obtain ⟨k, c⟩ := z; by_cases h : j < k
    · by_cases e : v = 0 <;> simp [insert, value, h, e]
    · by_cases e : j = k
      · subst k; by_cases d : v + c = 0
        · simp [insert, value, d]; linear_combination -(x j) * d
        · simp [insert, value, d]; ring
      · simp only [insert, h, ↓reduceIte, e, value, ih]; ring

private def add : Row n → Row n → Row n
  | [], t => t
  | (j, c) :: s, t => insert j c (add s t)

private lemma valueAdd (x : Vec n) (s t : Row n) :
    value x (add s t) = value x s + value x t := by
  induction s with
  | nil => simp [add, value]
  | cons z s ih => obtain ⟨j, c⟩ := z; simp [add, valueInsert, value, ih, add_assoc]

private def scale (v : ℤ) (s : Row n) : Row n :=
  if v = 0 then [] else s.map fun z => (z.1, v * z.2)

private lemma valueScale (x : Vec n) (v : ℤ) (s : Row n) :
    value x (scale v s) = v * value x s := by
  by_cases hv : v = 0
  · simp [hv, scale, value]
  · induction s with
    | nil => simp [scale, hv, value]
    | cons z s ih =>
      obtain ⟨j, c⟩ := z; unfold scale at *
      simp only [hv, ↓reduceIte] at ih
      simp only [hv, ↓reduceIte, List.map_cons, value, ih]; ring

private def act (A : Lin m n) (x : Vec n) : Vec m := fun j => value x (A j)

private def comb (B : Lin m n) : Row m → Row n
  | [] => []
  | (j, c) :: r => add (scale c (B j)) (comb B r)

private lemma valueComb (x : Vec n) (B : Lin m n) (r : Row m) :
    value x (comb B r) = value (act B x) r := by
  induction r with
  | nil => rfl
  | cons z r ih => obtain ⟨j, c⟩ := z; simp [value, comb, valueAdd, valueScale, ih, act]

private def prod (A : Lin m n) (B : Lin n l) : Lin m l := fun j => comb B (A j)

private def plus (A B : Lin m n) : Lin m n := fun j => add (A j) (B j)

private def times (t : ℤ) (A : Lin m n) : Lin m n := fun j => scale t (A j)

private def ident (n : ℕ) : Lin n n := fun j => [(j, 1)]

private lemma actProd (A : Lin m n) (B : Lin n l) (x : Vec l) :
    act (prod A B) x = act A (act B x) :=
  funext fun j => valueComb x B (A j)

private lemma actPlus (A B : Lin m n) (x : Vec n) :
    act (plus A B) x = act A x + act B x :=
  funext fun j => valueAdd x (A j) (B j)

private lemma actTimes (t : ℤ) (A : Lin m n) (x : Vec n) :
    act (times t A) x = t • act A x :=
  funext fun j => by rw [act, times, valueScale]; rfl

private lemma actId (x : Vec n) : act (ident n) x = x := by
  funext j
  simp [act, ident, value]

private lemma calcAdd (A : Lin m n) (x y : Vec n) : act A (x + y) = act A x + act A y := by
  funext j; change value (x + y) _ = value x _ + value y _
  induction A j with
  | nil => simp [value]
  | cons a l ih => obtain ⟨k, c⟩ := a; simp only [value, Pi.add_apply, ih]; ring

private lemma calcZ (A : Lin m n) (t : ℤ) (x : Vec n) : act A (t • x) = t • act A x := by
  funext j; change value (t • x) _ = t * value x _
  induction A j with
  | nil => simp [value]
  | cons z xs ih =>
    obtain ⟨k, c⟩ := z; rw [value, value, ih]
    change c * (t * x k) + t * value x xs = _; ring

private def toHom (A : Lin m n) : Vec n →+ Vec m
    where
  toFun := act A
  map_zero' := by have eq := calcZ A 0 (0 : Vec n); simpa only [zero_smul] using eq
  map_add' := calcAdd A

private lemma valueKronecker (c : Fin n) (s : Row n) :
    value (fun j => if j = c then 1 else 0) s =
      s.foldr (fun z a => if z.1 = c then z.2 + a else a) 0 := by
  induction s with
  | nil => rfl
  | cons z s ih => obtain ⟨j, g⟩ := z; by_cases h : j = c <;> simp [value, h, ih]

private lemma valueTotal (v : Vec n) (s : Row n) :
    value v s = ∑ j : Fin n, value (fun k => if k = j then 1 else 0) s * v j := by
  induction s with
  | nil => simp [value]
  | cons z t ih =>
    obtain ⟨k, c⟩ := z; simp only [value, add_mul, sum_add_distrib]
    rw [ih]; congr 1; simp [mul_ite, ite_mul]

private def diagonal (d : Fin n → ℕ) : Lin n n := fun j =>
  if d j = 0 then [] else [(j, (d j : ℤ))]

private lemma actDiag (d : Fin n → ℕ) (x : Vec n) (j : Fin n) :
    act (diagonal d) x j = (d j : ℤ) * x j := by
  by_cases h : d j = 0 <;> simp [act, diagonal, value, h]

private def isSmith (a n : ℕ) (B : Lin n n) (G : Lin n a) (C : Lin n n) (H : Lin n a)
    (S : Lin a n) (V Vi W Wi : Lin n n) (ds : Fin n → ℕ) : Prop :=
  G = prod B (prod C H) ∧
    prod G S = prod B C ∧
      prod V Vi = ident n ∧
        prod Vi V = ident n ∧
          prod W Wi = ident n ∧ prod Wi W = ident n ∧ prod (prod V C) W = diagonal ds

private def diagHom (V : Lin n n) (ds : Fin n → ℕ) : Vec n →+ (∀ j : Fin n, ZMod (ds j))
    where
  toFun x := fun j => (act V x j : ZMod (ds j))
  map_zero' := by
    funext j; have z := congrFun (toHom V).map_zero j
    change act V 0 j = 0 at z; change (act V 0 j : ZMod (ds j)) = 0; rw [z, Int.cast_zero]
  map_add' x
    y := by
    funext j; change (act V (x + y) j : ZMod (ds j)) = _
    rw [calcAdd, Pi.add_apply, Int.cast_add]; rfl

private lemma smithExact {a n : ℕ} (B : Lin n n) (G : Lin n a) (C : Lin n n) (H : Lin n a)
    (S : Lin a n) (V Vi W Wi : Lin n n) (ds : Fin n → ℕ)
    (inj : Function.Injective (act B)) (h : isSmith a n B G C H S V Vi W Wi ds) :
    let f := diagHom V ds
    Function.Surjective f ∧ ∀ x : Vec n, f x = 0 ↔ ∃ z : Vec a, act G z = act B x := by
  obtain ⟨g1, g2, v1, v2, w1, _, d⟩ := h; dsimp only; constructor
  · intro y; let x : Vec n := fun j => ZMod.cast (y j); refine ⟨act Vi x, ?_⟩; funext j
    change (act V (act Vi x) j : ZMod (ds j)) = y j; rw [← actProd, v1, actId]
    exact ZMod.intCast_zmod_cast _
  · intro x; constructor
    · intro z
      have div (j : Fin n) : (ds j : ℤ) ∣ act V x j :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun z j)
      choose u hu using div
      have hu' : act V x = act (diagonal ds) u := by funext j; rw [actDiag, hu]
      rw [← d, actProd, actProd] at hu'; have eq := congrArg (act Vi) hu'
      rw [← actProd Vi V, ← actProd Vi V, v2, actId, actId] at eq
      exact ⟨act S (act W u), by rw [← actProd, g2, actProd, ← eq]⟩
    · rintro ⟨u, hu⟩; rw [g1, actProd, actProd] at hu; have eq := inj hu; rw [← eq]
      funext j; change (act V (act C (act H u)) j : ZMod (ds j)) = 0
      let y := act H u; have yy : y = act W (act Wi y) := by rw [← actProd, w1, actId]
      have e : act V (act C y) = act (diagonal ds) (act Wi y) := by
        rw [← d, actProd, actProd, ← yy]
      rw [show act V (act C (act H u)) = act (diagonal ds) (act Wi y) from e, actDiag,
        Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

private abbrev I :=
  Fin 4

private abbrev J :=
  Fin 3

private abbrev C :=
  ZMod 4 × ZMod 4

private def p (i : I) : ℕ :=
  (![4, 12, 16, 28] : I → ℕ) i + 1

private def period (i : I) : ℕ :=
  (![3, 11, 15, 27] : I → ℕ) i + 1

private def root (i : I) : ℕ :=
  (![2, 2, 3, 2] : I → ℕ) i

private instance instOrder (i : I) : NeZero (period i) :=
  ⟨Nat.succ_ne_zero _⟩

private instance instMod (i : I) : NeZero (p i) :=
  ⟨Nat.succ_ne_zero _⟩

private instance instPrime (i : I) : Fact (p i).Prime :=
  ⟨by fin_cases i <;> decide⟩

private abbrev K (i : I) :=
  ZMod (p i)

private abbrev E (i : I) :=
  ZMod (period i)

private abbrev T (i : I) :=
  J → E i

private def char (i : I) (n : E i) : K i :=
  (root i : K i) ^ n.val

private def tot (i : I) (x : T i) : E i :=
  x 0 + x 1 + x 2

private def val (i : I) (x : T i) : K i :=
  char i (x 0) + char i (x 1) + char i (x 2) + char i (-tot i x)

private def phi (i : I) (x : T i) : T i := fun j => 4 * x j - tot i x

private def phase (u : C) : Fin 4 → ZMod 4 :=
  ![u.1, u.2, -(u.1 + u.2), 0]

private def tag (u : C) : Fin 3 :=
  if u = 0 then 0 else if u.1.val % 2 = 0 ∧ u.2.val % 2 = 0 then 2 else 1

private def res (i : I) : E i →+* ZMod 4 :=
  ZMod.castHom (show 4 ∣ period i by fin_cases i <;> decide) _

private def cls (i : I) (u : T i) : C :=
  (res i (u 0 + tot i u), res i (u 1 + tot i u))

private def twist (i : I) (c : C) : T i :=
  ![(c.1.val : E i), (c.2.val : E i), -((c.1.val : E i) + (c.2.val : E i))]

private lemma ontoC : ∀ i : I, ∀ c : C, cls i (twist i c) = c := by decide +kernel

private def orbit (u v : C) : Prop :=
  ∃ k : ZMod 4, (List.ofFn (fun j => phase u j + k)).Perm (List.ofFn (phase v))

private instance instOrbit (u v : C) : Decidable (orbit u v) := by
  unfold orbit
  infer_instance

private lemma orbitTypes : ∀ u v : C, orbit u v ↔ tag u = tag v := by decide +kernel

private lemma orbitSizes :
    ∀ k : J, (univ.filter (fun u : C => tag u = k)).card = (![1, 12, 3] : J → ℕ) k := by
  decide +kernel

private lemma chars :
    ∀ i : I,
      (char i 0 = 1 ∧ ∀ x : E i, char i x ≠ 0) ∧
        Function.Injective (char i) ∧
          (∀ y : K i, y ≠ 0 → ∃ x : E i, char i x = y) ∧
            ∀ x y : E i, char i (x + y) = char i x * char i y :=
  by decide +kernel

private lemma classAdd (i : I) (u v : T i) : cls i (u + v) = cls i u + cls i v := by
  apply Prod.ext <;> simp [cls, tot] <;> ring

private lemma classSub (i : I) (u v : T i) : cls i (u - v) = cls i u - cls i v := by
  have h := classAdd i (u - v) v; rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

private lemma phiAdd (i : I) (u v : T i) : phi i (u + v) = phi i u + phi i v := by
  funext j; simp [phi, tot]; ring

private lemma phiSub (i : I) (u v : T i) : phi i (u - v) = phi i u - phi i v := by
  funext j; simp [phi, tot]; ring

private lemma totalMap (i : I) (x : T i) : tot i (phi i x) = tot i x := by
  simp [tot, phi]; ring

private lemma phiClass (i : I) (x : T i) : cls i (phi i x) = 0 := by
  apply Prod.ext <;>
    simp [cls, totalMap, phi,
      show res i (4 : E i) = 0 from (map_ofNat (res i) 4).trans (by decide)]

private def sectionY (i : I) (y : T i) : T i :=
  let a (j : J) : E i := ((y j + tot i y).val / 4 : ℕ)
  fun j => if j = 0 then a j + (tot i y - tot i a) else a j

private lemma fourth (i : I) : res i (4 : E i) = 0 :=
  (map_ofNat (res i) 4).trans (by decide)

private lemma split4 :
    ∀ i : I, ∀ v : E i, res i v = 0 → (4 : E i) * ((v.val / 4 : ℕ) : E i) = v := by
  decide +kernel

private lemma cov (i : I) (u : T i) (h : cls i u = 0) : phi i (sectionY i u) = u := by
  let S := tot i u; let a (j : J) : E i := ((u j + S).val / 4 : ℕ)
  have h0 : res i (u 0 + S) = 0 := congrArg Prod.fst h
  have h1 : res i (u 1 + S) = 0 := congrArg Prod.snd h
  have h2 : res i (u 2 + S) = 0 := by
    have e : (u 0 + S) + (u 1 + S) + (u 2 + S) = 4 * S := by dsimp [S, tot]; ring
    have f := congrArg (res i) e; simp only [map_add, map_mul, fourth, zero_mul] at f
    rw [map_add] at h0 h1 ⊢; linear_combination f - h0 - h1
  have hv (j : J) : 4 * a j = u j + S := by
    apply split4 i; fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have sum : 4 * tot i a = 4 * S := by
    unfold tot; rw [mul_add, mul_add, hv, hv, hv]
    dsimp [S, tot]; ring
  have st : tot i (sectionY i u) = S := by
    change (a 0 + (S - (a 0 + a 1 + a 2))) + a 1 + a 2 = S; ring
  funext j; change 4 * (sectionY i u j) - tot i (sectionY i u) = u j; rw [st]
  by_cases z : j = 0
  · change 4 * (if j = 0 then a j + (S - tot i a) else a j) - S = u j
    rw [ite_eq_left z, mul_add, mul_sub, sum, sub_self, add_zero, hv]; ring
  · change 4 * (if j = 0 then a j + (S - tot i a) else a j) - S = u j
    rw [ite_eq_right z, hv]; ring

private def tors (i : I) : Finset (E i) :=
  univ.filter (fun x => 4 * x = 0)

private lemma fourElements : ∀ i : I, (tors i).card = 4 := by decide +kernel

private lemma ker16 (i : I) : (univ.filter (fun x : T i => phi i x = 0)).card = 16 := by
  let f (q : E i × E i) : T i := ![q.1, q.2, -(q.1 + q.2)]
  have inj : Function.Injective f := fun _ _ h => Prod.ext (congrFun h 0) (congrFun h 1)
  have eq : univ.filter (fun x : T i => phi i x = 0) = (tors i ×ˢ tors i).image f := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_image, mem_product, tors]
    constructor
    · intro hx; have hz := totalMap i x; rw [hx] at hz; change 0 = tot i x at hz
      have h (j : J) : 4 * x j = 0 := by
        have a := congrFun hx j
        change 4 * x j - tot i x = 0 at a; simpa only [← hz, sub_zero] using a
      refine ⟨(x 0, x 1), ⟨h 0, h 1⟩, ?_⟩; funext j
      fin_cases j <;>
        first
        | rfl
        | (change -(x 0 + x 1) = x 2; unfold tot at hz; linear_combination hz)
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have hz : tot i (f (x, y)) = 0 := by change x + y + -(x + y) = 0; ring
      funext j; change 4 * f (x, y) j - tot i (f (x, y)) = 0; rw [hz, sub_zero]
      fin_cases j
      · exact hx
      · exact hy
      · change 4 * (-(x + y)) = 0; rw [mul_neg, mul_add, hx, hy, add_zero, neg_zero]
  rw [eq, card_image_of_injective _ inj, card_product, fourElements]

private lemma fiber (i : I) (t u : T i) :
    (univ.filter (fun x : T i => t + phi i x = u)).card =
      if cls i t = cls i u then 16 else 0 := by
  by_cases h : cls i t = cls i u
  · let x := sectionY i (u - t)
    have hx : phi i x = u - t := cov i _ (by rw [classSub, h, sub_self])
    have e :
      (univ.filter (fun w : T i => t + phi i w = u)) =
        (univ.filter (fun v : T i => phi i v = 0)).image (fun v => v + x) := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_image]; constructor
      · intro he; refine ⟨w - x, ?_, sub_add_cancel ..⟩; rw [phiSub, hx]; abel_nf at he ⊢
        grind
      · rintro ⟨v, hv, rfl⟩; rw [phiAdd, hv, zero_add, hx]; abel
    rw [e, card_image_of_injective _ (add_left_injective x), ker16, ite_eq_left h]
  · rw [ite_eq_right h, card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr; intro x hx
    have e := congrArg (cls i) (mem_filter.mp hx).2
    rw [classAdd, phiClass, add_zero] at e; exact h e

private def count (i : I) (c : C) (l : K i) : ℕ :=
  (univ.filter (fun u : T i => cls i u = c ∧ val i u = l)).card

private def dist (i : I) (c : J) (l : K i) : ℕ :=
  ((![#[#[0, 1, 1, 1, 1], #[0, 1, 1, 1, 1], #[4, 0, 0, 0, 0]],
              #[#[0, 12, 14, 14, 1, 12, 1, 1, 12, 1, 14, 14, 12],
                #[8, 7, 9, 9, 9, 7, 9, 9, 7, 9, 9, 9, 7],
                #[20, 6, 8, 8, 8, 6, 8, 8, 6, 8, 8, 8, 6]],
              #[#[36, 21, 24, 6, 21, 6, 4, 4, 24, 24, 4, 4, 6, 21, 6, 24, 21],
                #[12, 14, 17, 16, 14, 16, 14, 14, 17, 17, 14, 14, 16, 14, 16, 17, 14],
                #[16, 18, 4, 20, 18, 20, 18, 18, 4, 4, 18, 18, 20, 18, 20, 4, 18]],
              #[#[48, 20, 76, 42, 49, 76, 44, 42, 76, 76, 49, 24, 20, 24, 44, 44, 24, 20,
                  24, 49, 76, 76, 42, 44, 76, 49, 42, 76, 20],
                #[48, 49, 47, 42, 49, 47, 44, 42, 47, 47, 49, 53, 49, 53, 44, 44, 53, 49,
                  53, 49, 47, 47, 42, 44, 47, 49, 42, 47, 49],
                #[68, 40, 38, 62, 40, 38, 64, 62, 38, 38, 40, 44, 40, 44, 64, 64, 44, 40,
                  44, 40, 38, 38, 62, 64, 38, 40, 62, 38, 40]]]
            i).getD
        c.val #[]).getD
    l.val 0

private def num (i : I) (c : C) (l : K i) : Fin (16 * p i) :=
  ⟨(c.1.val * 4 + c.2.val) * p i + l.val,
    by
    have ha := c.1.val_lt; have hb := c.2.val_lt; have hl := l.val_lt
    have hc : c.1.val * 4 + c.2.val < 16 := by omega
    have he := Nat.mul_le_mul_right (p i) (show c.1.val * 4 + c.2.val + 1 ≤ 16 by omega)
    rw [Nat.add_mul, one_mul] at he; omega⟩

private lemma keyInj (i : I) {c d : C} {l t : K i} :
    num i c l = num i d t ↔ c = d ∧ l = t := by
  constructor
  · intro h; have e := congrArg Fin.val h; change _ * p i + l.val = _ * p i + t.val at e
    have hl := l.val_lt; have ht := t.val_lt
    have ll : l.val = t.val := by
      have z := congrArg (fun x => x % p i) e
      simpa [Nat.add_mod, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt ht] using z
    have cc : c.1.val * 4 + c.2.val = d.1.val * 4 + d.2.val := by
      rw [ll, add_left_inj] at e; exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) e
    have ca := c.2.val_lt; have da := d.2.val_lt
    exact
      ⟨Prod.ext (ZMod.val_injective 4 (by omega)) (ZMod.val_injective 4 (by omega)),
        ZMod.val_injective _ ll⟩
  · rintro ⟨rfl, rfl⟩; rfl

private def h (i : I) : ℕ :=
  (![0, 2, 3, 6] : I → ℕ) i + 1

private instance instH (i : I) : NeZero (h i) :=
  ⟨Nat.succ_ne_zero _⟩

private abbrev A (i : I) :=
  Fin (h i)

private abbrev B (i : I) :=
  A i × (A i × A i)

private def pack (i : I) (r : ZMod 4) (a : A i) : E i :=
  (4 * a.val + r.val : ℕ)

private def digit (i : I) (u : E i) : A i :=
  Fin.ofNat _ (u.val / 4)

private lemma digitOK :
    ∀ i : I,
      (∀ r : ZMod 4, ∀ a : A i, res i (pack i r a) = r ∧ digit i (pack i r a) = a) ∧
        ∀ u : E i, pack i (res i u) (digit i u) = u :=
  by decide +kernel

private def fourthEntry {G : Type*} [AddCommGroup G] (v : J → G) : Fin 4 → G :=
  ![v 0, v 1, v 2, -(v 0 + v 1 + v 2)]

private def smallCls (s : J → ZMod 4) : C :=
  (s 0 - fourthEntry s 3, s 1 - fourthEntry s 3)

private def liftPhase (c : C) (r : ZMod 4) : J → ZMod 4 := fun j => r + phase c j.castSucc

private lemma roundPhase :
    (∀ s : J → ZMod 4, liftPhase (smallCls s) (fourthEntry s 3) = s) ∧
      ∀ c r, smallCls (liftPhase c r) = c ∧ fourthEntry (liftPhase c r) 3 = r :=
  by decide +kernel

private def reduce (i : I) (u : T i) : J → ZMod 4 :=
  res i ∘ u

private lemma classEq (i : I) (u : T i) : cls i u = smallCls (reduce i u) := by
  apply Prod.ext <;> simp [cls, smallCls, reduce, tot, fourthEntry] <;> abel

private def input (i : I) (c : C) (r : ZMod 4) (v : B i) : T i :=
  let w : J → A i := ![v.1, v.2.1, v.2.2]
  fun j => pack i (liftPhase c r j) (w j)

private lemma phaseIn (i : I) (c : C) (r : ZMod 4) (v : B i) :
    reduce i (input i c r v) = liftPhase c r := by funext j; exact ((digitOK i).1 _ _).1

private def params (i : I) (c : C) : (ZMod 4 × B i) ≃ { u : T i // cls i u = c }
    where
  toFun q := ⟨input i c q.1 q.2, by rw [classEq, phaseIn]; exact (roundPhase.2 c q.1).1⟩
  invFun
    u :=
    (fourthEntry (reduce i u.val) 3, digit i (u.val 0), digit i (u.val 1),
      digit i (u.val 2))
  left_inv
    q := by
    rcases q with ⟨r, a, b, d⟩; apply Prod.ext
    · change fourthEntry (reduce i (input i c r (a, b, d))) 3 = r; rw [phaseIn]
      exact (roundPhase.2 c r).2
    · apply Prod.ext
      · exact ((digitOK i).1 _ a).2
      · exact Prod.ext ((digitOK i).1 _ b).2 ((digitOK i).1 _ d).2
  right_inv
    u := by
    apply Subtype.ext; have e := roundPhase.1 (reduce i u.val)
    rw [← classEq, u.property] at e; funext j
    fin_cases j <;>
      first
      |
        exact
          (congrArg (fun a => pack i a (digit i (u.val 0))) (congrFun e 0)).trans
            ((digitOK i).2 _)
      |
        exact
          (congrArg (fun a => pack i a (digit i (u.val 1))) (congrFun e 1)).trans
            ((digitOK i).2 _)
      |
        exact
          (congrArg (fun a => pack i a (digit i (u.val 2))) (congrFun e 2)).trans
            ((digitOK i).2 _)

private def species : J → C :=
  ![(0, 0), (0, 1), (0, 2)]

private def pid (c : C) : Fin 16 :=
  Fin.ofNat _ (4 * c.1.val + c.2.val)

private def forward (c : C) : Fin 4 → Fin 4 :=
  (![![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 2, 1, 3], ![1, 0, 2, 3],
      ![0, 2, 3, 1], ![0, 1, 3, 2], ![2, 0, 1, 3], ![0, 1, 3, 2], ![1, 0, 3, 2],
      ![0, 2, 3, 1], ![1, 3, 0, 2], ![1, 2, 0, 3], ![2, 1, 0, 3], ![0, 3, 1, 2],
      ![0, 3, 2, 1]]
    (pid c))

private def backward (c : C) : Fin 4 → Fin 4 :=
  (![![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 2, 1, 3], ![1, 0, 2, 3],
      ![0, 3, 1, 2], ![0, 1, 3, 2], ![1, 2, 0, 3], ![0, 1, 3, 2], ![1, 0, 3, 2],
      ![0, 3, 1, 2], ![2, 0, 3, 1], ![2, 0, 1, 3], ![2, 1, 0, 3], ![0, 2, 3, 1],
      ![0, 3, 2, 1]]
    (pid c))

private lemma swaps :
    ∀ c : C, (∀ j, backward c (forward c j) = j) ∧ ∀ j, forward c (backward c j) = j := by
  decide +kernel

private def permutation (c : C) : Equiv.Perm (Fin 4) :=
  ⟨forward c, backward c, (swaps c).1, (swaps c).2⟩

private def trim {G : Type*} (v : Fin 4 → G) : J → G :=
  ![v 0, v 1, v 2]

private def change {G : Type*} [AddCommGroup G] (π : Equiv.Perm (Fin 4)) (v : J → G) :
    J → G :=
  trim (fourthEntry v ∘ π)

private lemma allFour {G : Type*} [AddCommGroup G] (π : Equiv.Perm (Fin 4)) (v : J → G) :
    fourthEntry (change π v) = fourthEntry v ∘ π := by
  have zz : (∑ j : Fin 4, fourthEntry v (π j)) = 0 := by
    rw [Equiv.sum_comp π]
    simp [fourthEntry, Fin.sum_univ_four]
  funext j; fin_cases j
  · rfl
  · rfl
  · rfl
  · let a := fourthEntry v (π 0) + fourthEntry v (π 1) + fourthEntry v (π 2)
    let b := fourthEntry v (π 3); change -a = b; rw [Fin.sum_univ_four] at zz
    change a + b = 0 at zz
    calc
      -a = -a + (a + b) := by rw [zz, add_zero]
      _ = b := by abel

private lemma cancel {G : Type*} [AddCommGroup G] (π : Equiv.Perm (Fin 4)) (v : J → G) :
    change π.symm (change π v) = v := by
  unfold change
  rw [show fourthEntry (trim (fourthEntry v ∘ π)) = _ from allFour π v]; funext j
  fin_cases j <;> simp [trim, fourthEntry]

private def equivMove {G : Type*} [AddCommGroup G] (π : Equiv.Perm (Fin 4)) :
    (J → G) ≃ (J → G) :=
  ⟨change π, change π.symm, cancel π, cancel π.symm⟩

private lemma transform (c : C) :
    ∀ v : J → ZMod 4,
      smallCls (change (permutation c) v) = species (tag c) ↔ smallCls v = c :=
  (by decide +kernel :
      ∀ c : C,
        ∀ v : J → ZMod 4,
          smallCls (change (permutation c) v) = species (tag c) ↔ smallCls v = c)
    c

private lemma compatible (i : I) (π : Equiv.Perm (Fin 4)) (u : T i) :
    reduce i (change π u) = change π (reduce i u) := by
  have e (j : Fin 4) : res i (fourthEntry u j) = fourthEntry (reduce i u) j := by
    fin_cases j <;> simp [fourthEntry, reduce]
  funext j
  fin_cases j <;>
    first
    | exact e (π 0)
    | exact e (π 1)
    | exact e (π 2)

private lemma unchanged (i : I) (π : Equiv.Perm (Fin 4)) (u : T i) :
    val i (change π u) = val i u := by
  have v (x : T i) : val i x = ∑ j : Fin 4, char i (fourthEntry x j) := by
    simp [val, tot, Fin.sum_univ_four, fourthEntry]
  rw [v, v, allFour]; exact Equiv.sum_comp π (fun j => char i (fourthEntry u j))

private lemma transportCount {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (P : A → Prop) (Q : B → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q (e x)) : (univ.filter P).card = (univ.filter Q).card := by
  calc
    _ = ∑ x : A, (if P x then 1 else 0 : ℕ) := by simp
    _ = ∑ x : A, (if Q (e x) then 1 else 0 : ℕ) :=
      (sum_congr rfl (fun x _ => if_congr (h x) rfl rfl))
    _ = ∑ x : B, (if Q x then 1 else 0 : ℕ) :=
      (Equiv.sum_comp e (fun x : B => if Q x then (1 : ℕ) else 0))
    _ = _ := by simp

private lemma reduceOrbit (i : I) (c : C) (l : K i) :
    count i c l = count i (species (tag c)) l := by
  let π := permutation c; let e : T i ≃ T i := equivMove π
  have same (x : T i) : cls i (e x) = species (tag c) ↔ cls i x = c := by
    have a : cls i (e x) = smallCls (change π (reduce i x)) :=
      (classEq i (change π x)).trans (congrArg smallCls (compatible i π x))
    exact
      (congrArg (· = species (tag c)) a).to_iff.trans
        ((transform c (reduce i x)).trans (congrArg (· = c) (classEq i x)).to_iff.symm)
  have pr (x : T i) : val i (e x) = val i x := unchanged i π x
  exact
    transportCount e (fun u => cls i u = c ∧ val i u = l)
      (fun u => cls i u = species (tag c) ∧ val i u = l)
      (fun x => and_congr (same x).symm ((congrArg (· = l) (pr x)).to_iff.symm))

private def hist {n : ℕ} (t : List (Fin n)) : Array ℕ :=
  t.foldl (fun z k => z.modify k.val (· + 1)) (Array.replicate n 0)

private lemma countFold {n : ℕ} (l : List (Fin n)) (z : Array ℕ) (hz : z.size = n)
    (k : Fin n) :
    (l.foldl (fun z a => z.modify a.val (· + 1)) z).getD k.val 0 =
      z.getD k.val 0 + l.count k := by
  induction l generalizing z with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih _ (by simpa using hz)]; by_cases h : a = k
    · subst a; simp [Array.getD, hz, k.isLt, Array.getElem_modify]; omega
    · have ne : a.val ≠ k.val := fun e => h (Fin.ext e)
      simp [h, Array.getD, hz, k.isLt, Array.getElem_modify, ne]

private def args (i : I) : List (B i) :=
  (List.finRange (h i)).product ((List.finRange (h i)).product (List.finRange (h i)))

private def trace (i : I) (c : C) (r : ZMod 4) (b : B i) : Fin (p i) :=
  ⟨(val i (input i c r b)).val, (val i (input i c r b)).val_lt⟩

private def hs (i : I) (j : J) (r : ZMod 4) : Array ℕ :=
  hist ((args i).map (trace i (species j) r))

private def bank (i : I) (j : J) (r : ZMod 4) : Array ℕ :=
  ((![#[#[#[0, 0, 0, 0, 1], #[0, 0, 0, 1, 0], #[0, 1, 0, 0, 0], #[0, 0, 1, 0, 0]],
                #[#[0, 0, 1, 0, 0], #[0, 0, 0, 0, 1], #[0, 0, 0, 1, 0], #[0, 1, 0, 0, 0]],
                #[#[1, 0, 0, 0, 0], #[1, 0, 0, 0, 0], #[1, 0, 0, 0, 0],
                  #[1, 0, 0, 0, 0]]],
              #[#[#[0, 12, 4, 0, 1, 0, 0, 0, 0, 0, 4, 6, 0],
                  #[0, 0, 0, 6, 0, 12, 0, 1, 0, 0, 4, 4, 0],
                  #[0, 0, 6, 4, 0, 0, 0, 0, 0, 1, 0, 4, 12],
                  #[0, 0, 4, 4, 0, 0, 1, 0, 12, 0, 6, 0, 0]],
                #[#[2, 0, 1, 5, 3, 3, 3, 2, 2, 1, 2, 1, 2],
                  #[2, 2, 5, 1, 3, 0, 1, 3, 2, 2, 1, 2, 3],
                  #[2, 2, 1, 2, 1, 2, 2, 3, 3, 3, 5, 1, 0],
                  #[2, 3, 2, 1, 2, 2, 3, 1, 0, 3, 1, 5, 2]],
                #[#[5, 1, 2, 2, 0, 2, 4, 4, 2, 0, 2, 2, 1],
                  #[5, 2, 2, 2, 4, 1, 0, 0, 1, 4, 2, 2, 2],
                  #[5, 1, 2, 2, 0, 2, 4, 4, 2, 0, 2, 2, 1],
                  #[5, 2, 2, 2, 4, 1, 0, 0, 1, 4, 2, 2, 2]]],
              #[#[#[12, 1, 12, 0, 1, 0, 0, 0, 12, 12, 0, 0, 0, 1, 0, 12, 1],
                  #[0, 4, 12, 0, 4, 0, 0, 0, 12, 12, 0, 0, 0, 4, 0, 12, 4],
                  #[24, 4, 0, 6, 4, 6, 0, 0, 0, 0, 0, 0, 6, 4, 6, 0, 4],
                  #[0, 12, 0, 0, 12, 0, 4, 4, 0, 0, 4, 4, 0, 12, 0, 0, 12]],
                #[#[0, 4, 4, 3, 4, 3, 5, 5, 4, 4, 5, 5, 3, 4, 3, 4, 4],
                  #[8, 4, 4, 5, 4, 5, 1, 1, 4, 4, 1, 1, 5, 4, 5, 4, 4],
                  #[4, 4, 4, 2, 4, 2, 5, 5, 4, 4, 5, 5, 2, 4, 2, 4, 4],
                  #[0, 2, 5, 6, 2, 6, 3, 3, 5, 5, 3, 3, 6, 2, 6, 5, 2]],
                #[#[0, 4, 2, 4, 4, 4, 6, 6, 2, 2, 6, 6, 4, 4, 4, 2, 4],
                  #[8, 5, 0, 6, 5, 6, 3, 3, 0, 0, 3, 3, 6, 5, 6, 0, 5],
                  #[0, 4, 2, 4, 4, 4, 6, 6, 2, 2, 6, 6, 4, 4, 4, 2, 4],
                  #[8, 5, 0, 6, 5, 6, 3, 3, 0, 0, 3, 3, 6, 5, 6, 0, 5]]],
              #[#[#[12, 16, 28, 0, 1, 24, 18, 18, 24, 16, 24, 12, 4, 12, 18, 8, 0, 0, 0,
                    0, 12, 24, 24, 0, 0, 24, 0, 24, 0],
                  #[12, 4, 0, 18, 0, 28, 18, 0, 16, 24, 1, 0, 0, 12, 0, 18, 0, 16, 12, 24,
                    24, 12, 0, 8, 24, 24, 24, 24, 0],
                  #[12, 0, 24, 0, 24, 0, 0, 24, 24, 12, 0, 0, 0, 0, 8, 18, 12, 4, 12, 24,
                    16, 24, 18, 18, 24, 1, 0, 28, 16],
                  #[12, 0, 24, 24, 24, 24, 8, 0, 12, 24, 24, 12, 16, 0, 18, 0, 12, 0, 0,
                    1, 24, 16, 0, 18, 28, 0, 18, 0, 4]],
                #[#[12, 12, 10, 12, 12, 9, 12, 6, 9, 12, 12, 12, 9, 12, 12, 10, 15, 15,
                    14, 17, 15, 11, 7, 10, 16, 8, 17, 12, 13],
                  #[12, 9, 16, 6, 17, 10, 12, 17, 12, 11, 12, 15, 13, 12, 10, 12, 14, 12,
                    12, 8, 9, 15, 12, 10, 12, 12, 7, 9, 15],
                  #[12, 13, 12, 17, 8, 16, 10, 7, 11, 15, 17, 14, 15, 15, 10, 12, 12, 9,
                    12, 12, 12, 9, 6, 12, 9, 12, 12, 10, 12],
                  #[12, 15, 9, 7, 12, 12, 10, 12, 15, 9, 8, 12, 12, 14, 12, 10, 12, 13,
                    15, 12, 11, 12, 17, 12, 10, 17, 6, 16, 9]],
                #[#[17, 12, 5, 18, 12, 14, 14, 13, 7, 12, 8, 12, 8, 10, 18, 18, 10, 8, 12,
                    8, 12, 7, 13, 14, 14, 12, 18, 5, 12],
                  #[17, 8, 14, 13, 8, 5, 18, 18, 12, 7, 12, 10, 12, 12, 14, 14, 12, 12,
                    10, 12, 7, 12, 18, 18, 5, 8, 13, 14, 8],
                  #[17, 12, 5, 18, 12, 14, 14, 13, 7, 12, 8, 12, 8, 10, 18, 18, 10, 8, 12,
                    8, 12, 7, 13, 14, 14, 12, 18, 5, 12],
                  #[17, 8, 14, 13, 8, 5, 18, 18, 12, 7, 12, 10, 12, 12, 14, 14, 12, 12,
                    10, 12, 7, 12, 18, 18, 5, 8, 13, 14, 8]]]]
            i).getD
        j.val #[]).getD
    r.val #[]

private lemma H0x0x0 : hs 0 0 0 = bank 0 0 0 := by decide +kernel

private lemma H0x0x1 : hs 0 0 1 = bank 0 0 1 := by decide +kernel

private lemma H0x0x2 : hs 0 0 2 = bank 0 0 2 := by decide +kernel

private lemma H0x0x3 : hs 0 0 3 = bank 0 0 3 := by decide +kernel

private lemma H0x1x0 : hs 0 1 0 = bank 0 1 0 := by decide +kernel

private lemma H0x1x1 : hs 0 1 1 = bank 0 1 1 := by decide +kernel

private lemma H0x1x2 : hs 0 1 2 = bank 0 1 2 := by decide +kernel

private lemma H0x1x3 : hs 0 1 3 = bank 0 1 3 := by decide +kernel

private lemma H0x2x0 : hs 0 2 0 = bank 0 2 0 := by decide +kernel

private lemma H0x2x1 : hs 0 2 1 = bank 0 2 1 := by decide +kernel

private lemma H0x2x2 : hs 0 2 2 = bank 0 2 2 := by decide +kernel

private lemma H0x2x3 : hs 0 2 3 = bank 0 2 3 := by decide +kernel

private lemma H0 (j : J) (r : ZMod 4) : hs 0 j r = bank 0 j r := by
  fin_cases j <;> fin_cases r
  · exact H0x0x0
  · exact H0x0x1
  · exact H0x0x2
  · exact H0x0x3
  · exact H0x1x0
  · exact H0x1x1
  · exact H0x1x2
  · exact H0x1x3
  · exact H0x2x0
  · exact H0x2x1
  · exact H0x2x2
  · exact H0x2x3

private lemma H1x0x0 : hs 1 0 0 = bank 1 0 0 := by decide +kernel

private lemma H1x0x1 : hs 1 0 1 = bank 1 0 1 := by decide +kernel

private lemma H1x0x2 : hs 1 0 2 = bank 1 0 2 := by decide +kernel

private lemma H1x0x3 : hs 1 0 3 = bank 1 0 3 := by decide +kernel

private lemma H1x1x0 : hs 1 1 0 = bank 1 1 0 := by decide +kernel

private lemma H1x1x1 : hs 1 1 1 = bank 1 1 1 := by decide +kernel

private lemma H1x1x2 : hs 1 1 2 = bank 1 1 2 := by decide +kernel

private lemma H1x1x3 : hs 1 1 3 = bank 1 1 3 := by decide +kernel

private lemma H1x2x0 : hs 1 2 0 = bank 1 2 0 := by decide +kernel

private lemma H1x2x1 : hs 1 2 1 = bank 1 2 1 := by decide +kernel

private lemma H1x2x2 : hs 1 2 2 = bank 1 2 2 := by decide +kernel

private lemma H1x2x3 : hs 1 2 3 = bank 1 2 3 := by decide +kernel

private lemma H1 (j : J) (r : ZMod 4) : hs 1 j r = bank 1 j r := by
  fin_cases j <;> fin_cases r
  · exact H1x0x0
  · exact H1x0x1
  · exact H1x0x2
  · exact H1x0x3
  · exact H1x1x0
  · exact H1x1x1
  · exact H1x1x2
  · exact H1x1x3
  · exact H1x2x0
  · exact H1x2x1
  · exact H1x2x2
  · exact H1x2x3

private lemma H2x0x0 : hs 2 0 0 = bank 2 0 0 := by decide +kernel

private lemma H2x0x1 : hs 2 0 1 = bank 2 0 1 := by decide +kernel

private lemma H2x0x2 : hs 2 0 2 = bank 2 0 2 := by decide +kernel

private lemma H2x0x3 : hs 2 0 3 = bank 2 0 3 := by decide +kernel

private lemma H2x1x0 : hs 2 1 0 = bank 2 1 0 := by decide +kernel

private lemma H2x1x1 : hs 2 1 1 = bank 2 1 1 := by decide +kernel

private lemma H2x1x2 : hs 2 1 2 = bank 2 1 2 := by decide +kernel

private lemma H2x1x3 : hs 2 1 3 = bank 2 1 3 := by decide +kernel

private lemma H2x2x0 : hs 2 2 0 = bank 2 2 0 := by decide +kernel

private lemma H2x2x1 : hs 2 2 1 = bank 2 2 1 := by decide +kernel

private lemma H2x2x2 : hs 2 2 2 = bank 2 2 2 := by decide +kernel

private lemma H2x2x3 : hs 2 2 3 = bank 2 2 3 := by decide +kernel

private lemma H2 (j : J) (r : ZMod 4) : hs 2 j r = bank 2 j r := by
  fin_cases j <;> fin_cases r
  · exact H2x0x0
  · exact H2x0x1
  · exact H2x0x2
  · exact H2x0x3
  · exact H2x1x0
  · exact H2x1x1
  · exact H2x1x2
  · exact H2x1x3
  · exact H2x2x0
  · exact H2x2x1
  · exact H2x2x2
  · exact H2x2x3

private lemma H3x0x0 : hs 3 0 0 = bank 3 0 0 := by decide +kernel

private lemma H3x0x1 : hs 3 0 1 = bank 3 0 1 := by decide +kernel

private lemma H3x0x2 : hs 3 0 2 = bank 3 0 2 := by decide +kernel

private lemma H3x0x3 : hs 3 0 3 = bank 3 0 3 := by decide +kernel

private lemma H3x1x0 : hs 3 1 0 = bank 3 1 0 := by decide +kernel

private lemma H3x1x1 : hs 3 1 1 = bank 3 1 1 := by decide +kernel

private lemma H3x1x2 : hs 3 1 2 = bank 3 1 2 := by decide +kernel

private lemma H3x1x3 : hs 3 1 3 = bank 3 1 3 := by decide +kernel

private lemma H3x2x0 : hs 3 2 0 = bank 3 2 0 := by decide +kernel

private lemma H3x2x1 : hs 3 2 1 = bank 3 2 1 := by decide +kernel

private lemma H3x2x2 : hs 3 2 2 = bank 3 2 2 := by decide +kernel

private lemma H3x2x3 : hs 3 2 3 = bank 3 2 3 := by decide +kernel

private lemma H3 (j : J) (r : ZMod 4) : hs 3 j r = bank 3 j r := by
  fin_cases j <;> fin_cases r
  · exact H3x0x0
  · exact H3x0x1
  · exact H3x0x2
  · exact H3x0x3
  · exact H3x1x0
  · exact H3x1x1
  · exact H3x1x2
  · exact H3x1x3
  · exact H3x2x0
  · exact H3x2x1
  · exact H3x2x2
  · exact H3x2x3

private lemma agreed (i : I) (j : J) (r : ZMod 4) : hs i j r = bank i j r := by
  fin_cases i
  · exact H0 j r
  · exact H1 j r
  · exact H2 j r
  · exact H3 j r

private lemma totals :
    ∀ i : I, ∀ j : J, ∀ l : K i, (∑ r : ZMod 4, (bank i j r).getD l.val 0) = dist i j l :=
  by decide +kernel

private lemma bins (i : I) (j : J) (r : ZMod 4) (l : K i) :
    (bank i j r).getD l.val 0 =
      (univ.filter (fun b : B i => val i (input i (species j) r b) = l)).card := by
  let k : Fin (p i) := ⟨l.val, l.val_lt⟩
  have z :
    (hist ((args i).map (trace i (species j) r))).getD k.val 0 =
      ((args i).map (trace i (species j) r)).count k :=
    by unfold hist; rw [countFold _ _ (by simp)]; simp [Array.getD, k.isLt]
  rw [← agreed]; change (hist _).getD k.val 0 = _; rw [z]; let f := trace i (species j) r
  have eq :
    ((args i).filter (fun v => decide (f v = k))).toFinset =
      univ.filter (fun b : B i => val i (input i (species j) r b) = l) := by
    ext ⟨a, b, c⟩
    simp [args, f, trace, k, Fin.ext_iff, (ZMod.val_injective (p i)).eq_iff]
  have nd : (args i).Nodup :=
    (List.nodup_finRange _).product
      ((List.nodup_finRange _).product (List.nodup_finRange _))
  rw [← eq, List.toFinset_card_of_nodup (nd.filter _)]
  simp [List.count_eq_length_filter, List.filter_map]; congr 2

private lemma countEq (i : I) (c : C) (l : K i) : count i c l = dist i (tag c) l := by
  rw [reduceOrbit]; let C := species (tag c); let e := params i C
  have cut :
    count i C l =
      ∑ u : { u : T i // cls i u = C }, (if val i u.val = l then 1 else 0 : ℕ) := by
    let A := univ.filter (fun u : T i => cls i u = C ∧ val i u = l)
    let B := univ.filter (fun u : { u : T i // cls i u = C } => val i u.val = l)
    have eq : B.image Subtype.val = A := by ext y; simp [A, B, and_comm]
    change A.card = _; rw [← eq, card_image_of_injective _ Subtype.val_injective]
    simp [B]
  rw [cut, ← e.sum_comp, Fintype.sum_prod_type]; apply Eq.trans _ (totals i (tag c) l)
  apply sum_congr rfl; intro r _; rw [bins]
  change (∑ b : B i, if val i (input i C r b) = l then 1 else 0 : ℕ) = _; simp [C]

private def cert0x0 : Array (List (ℕ × ℤ)) :=
  #[[], [], [(0, 4)]]

private def cert0x1 : Array (List (ℕ × ℤ)) :=
  #[[], [], [(0, 4)]]

private def cert0x2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [(3, 1)], [(4, 1)]]

private def cert0x3 : Array (List (ℕ × ℤ)) :=
  #[[(0, 1)], [], [], [(1, 1)], [(2, 1)]]

private def cert0x4 : Array (List (ℕ × ℤ)) :=
  #[[(2, 1)], [(0, 1)], [(1, 1)]]

private def cert0x5 : Array (List (ℕ × ℤ)) :=
  #[[(1, 1)], [(2, 1)], [(0, 1)]]

private def cert0 : Array (Array (List (ℕ × ℤ))) :=
  #[cert0x0, cert0x1, cert0x2, cert0x3, cert0x4, cert0x5]

private def cert1x0 : Array (List (ℕ × ℤ)) :=
  #[[(1, 12), (2, 14), (3, 14), (5, 12), (8, 12), (10, 14), (11, 14), (12, 12)],
    [(0, 8), (1, 7), (2, 9), (3, 9), (5, 7), (8, 7), (10, 9), (11, 9), (12, 7)],
    [(0, 20), (1, 6), (2, 8), (3, 8), (5, 6), (8, 6), (10, 8), (11, 8), (12, 6)]]

private def cert1x1 : Array (List (ℕ × ℤ)) :=
  #[[(0, -14), (1, -310), (2, 1404)], [(0, -25), (1, -552), (2, 2496)],
    [(0, -48), (1, -1058), (2, 4784)]]

private def cert1x2 : Array (List (ℕ × ℤ)) :=
  #[[(0, -56), (1, 89), (2, 111), (3, 111), (5, 89), (8, 89), (10, 111), (11, 111),
      (12, 89)],
    [(0, -2), (1, 5), (2, 4), (3, 4), (5, 5), (8, 5), (10, 4), (11, 4), (12, 5)],
    [(0, -1), (1, 2), (2, 2), (3, 2), (5, 2), (8, 2), (10, 2), (11, 2), (12, 2)]]

private def cert1x3 : Array (List (ℕ × ℤ)) :=
  #[[(0, -2), (1, -44), (2, 199)], [(1, 1), (2, -2)], [(0, -1), (1, -23), (2, 102)], [],
    [], [], [], [], [], [], [], [], []]

private def cert1x4 : Array (List (ℕ × ℤ)) :=
  #[[(1, 23), (2, -12)], [(0, 4), (1, -8), (2, 3)], [(0, 23), (1, -34), (2, 11)]]

private def cert1x5 : Array (List (ℕ × ℤ)) :=
  #[[(0, -14), (1, -155), (2, 27)], [(0, -25), (1, -276), (2, 48)],
    [(0, -48), (1, -529), (2, 92)]]

private def cert1 : Array (Array (List (ℕ × ℤ))) :=
  #[cert1x0, cert1x1, cert1x2, cert1x3, cert1x4, cert1x5]

private def cert2x0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 36), (2, 24), (3, 6), (5, 6), (6, 4), (7, 4), (8, 24), (9, 24), (10, 4), (11, 4),
      (12, 6), (14, 6), (15, 24)],
    [(0, 12), (2, 17), (3, 16), (5, 16), (6, 14), (7, 14), (8, 17), (9, 17), (10, 14),
      (11, 14), (12, 16), (14, 16), (15, 17)],
    [(0, 16), (2, 4), (3, 20), (5, 20), (6, 18), (7, 18), (8, 4), (9, 4), (10, 18),
      (11, 18), (12, 20), (14, 20), (15, 4)]]

private def cert2x1 : Array (List (ℕ × ℤ)) :=
  #[[(0, -132), (1, 152310), (2, -2312)], [(0, -53), (1, 60476), (2, -918)],
    [(0, -52), (1, 60476), (2, -918)]]

private def cert2x2 : Array (List (ℕ × ℤ)) :=
  #[[(0, 4), (2, -13), (3, 4), (5, 4), (6, 4), (7, 4), (8, -13), (9, -13), (10, 4),
      (11, 4), (12, 4), (14, 4), (15, -13)],
    [(0, -2), (2, 6), (3, -543), (5, -543), (6, -502), (7, -502), (8, 6), (9, 6),
      (10, -502), (11, -502), (12, -543), (14, -543), (15, 6)],
    [(0, -132), (2, 396), (3, -35772), (5, -35772), (6, -33071), (7, -33071), (8, 396),
      (9, 396), (10, -33071), (11, -33071), (12, -35772), (14, -35772), (15, 396)]]

private def cert2x3 : Array (List (ℕ × ℤ)) :=
  #[[(0, -3), (1, 3511), (2, -53)], [], [(0, -1), (1, 1080), (2, -16)],
    [(1, -1), (2, -12)], [], [], [(2, 13)], [], [], [], [], [], [], [], [], [], []]

private def cert2x4 : Array (List (ℕ × ℤ)) :=
  #[[(1, -1), (2, 1)], [(0, 27), (1, -28), (2, -40)],
    [(0, 30238), (1, -31356), (2, -44799)]]

private def cert2x5 : Array (List (ℕ × ℤ)) :=
  #[[(0, -132), (1, 76155), (2, -68)], [(0, -53), (1, 30238), (2, -27)],
    [(0, -52), (1, 30238), (2, -27)]]

private def cert2 : Array (Array (List (ℕ × ℤ))) :=
  #[cert2x0, cert2x1, cert2x2, cert2x3, cert2x4, cert2x5]

private def cert3x0 : Array (List (ℕ × ℤ)) :=
  #[[(0, 48), (1, 20), (2, 76), (3, 42), (5, 76), (6, 44), (7, 42), (8, 76), (9, 76),
      (11, 24), (12, 20), (13, 24), (14, 44), (15, 44), (16, 24), (17, 20), (18, 24),
      (20, 76), (21, 76), (22, 42), (23, 44), (24, 76), (26, 42), (27, 76), (28, 20)],
    [(0, 48), (1, 49), (2, 47), (3, 42), (5, 47), (6, 44), (7, 42), (8, 47), (9, 47),
      (11, 53), (12, 49), (13, 53), (14, 44), (15, 44), (16, 53), (17, 49), (18, 53),
      (20, 47), (21, 47), (22, 42), (23, 44), (24, 47), (26, 42), (27, 47), (28, 49)],
    [(0, 68), (1, 40), (2, 38), (3, 62), (5, 38), (6, 64), (7, 62), (8, 38), (9, 38),
      (11, 44), (12, 40), (13, 44), (14, 64), (15, 64), (16, 44), (17, 40), (18, 44),
      (20, 38), (21, 38), (22, 62), (23, 64), (24, 38), (26, 62), (27, 38), (28, 40)]]

private def cert3x1 : Array (List (ℕ × ℤ)) :=
  #[[(0, -4156), (1, 119824), (2, -1437878)], [(0, -4127), (1, 119012), (2, -1428134)],
    [(0, -5818), (1, 167742), (2, -2012890)]]

private def cert3x2 : Array (List (ℕ × ℤ)) :=
  #[[(0, -56), (1, -811), (2, 4759), (3, -224), (5, 4759), (6, -168), (7, -224),
      (8, 4759), (9, 4759), (11, -699), (12, -811), (13, -699), (14, -168), (15, -168),
      (16, -699), (17, -811), (18, -699), (20, 4759), (21, 4759), (22, -224), (23, -168),
      (24, 4759), (26, -224), (27, 4759), (28, -811)],
    [(0, 8350), (1, 125251), (2, -709750), (3, 33220), (5, -709750), (6, 24930),
      (7, 33220), (8, -709750), (9, -709750), (11, 108671), (12, 125251), (13, 108671),
      (14, 24930), (15, 24930), (16, 108671), (17, 125251), (18, 108671), (20, -709750),
      (21, -709750), (22, 33220), (23, 24930), (24, -709750), (26, 33220), (27, -709750),
      (28, 125251)],
    [(0, 696), (1, 10440), (2, -59160), (3, 2769), (5, -59160), (6, 2078), (7, 2769),
      (8, -59160), (9, -59160), (11, 9058), (12, 10440), (13, 9058), (14, 2078),
      (15, 2078), (16, 9058), (17, 10440), (18, 9058), (20, -59160), (21, -59160),
      (22, 2769), (23, 2078), (24, -59160), (26, 2769), (27, -59160), (28, 10440)]]

private def cert3x3 : Array (List (ℕ × ℤ)) :=
  #[[(0, -85), (1, 2450), (2, 32550)], [(1, 1), (2, -2790)],
    [(0, -1), (1, 29), (2, -3126)], [(2, -64449)], [], [], [(2, -1)], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def cert3x4 : Array (List (ℕ × ℤ)) :=
  #[[(0, 97), (1, 1), (2, -70)], [(0, -29079), (1, 58), (2, 20731)],
    [(0, -70291), (1, 140), (2, 50112)]]

private def cert3x5 : Array (List (ℕ × ℤ)) :=
  #[[(0, -4156), (1, 59912), (2, -24791)], [(0, -4127), (1, 59506), (2, -24623)],
    [(0, -5818), (1, 83871), (2, -34705)]]

private def cert3 : Array (Array (List (ℕ × ℤ))) :=
  #[cert3x0, cert3x1, cert3x2, cert3x3, cert3x4, cert3x5]

private def mat (i : I) (j : ℕ) {m n : ℕ} [NeZero n] : Lin m n := fun r =>
  (((![cert0, cert1, cert2, cert3] i).getD j #[]).getD r.val []).map fun a =>
    (Fin.ofNat n a.1, a.2)

private def ds : I → J → ℕ :=
  ![![4, 0, 0], ![1, 2, 52], ![1, 2, 34], ![1, 2, 58]]

private def G (i : I) : Lin 3 (p i) :=
  mat i 0

private lemma cert :
    ∀ i : I,
      isSmith (p i) 3 (ident 3) (G i) (mat i 1) (mat i 2) (mat i 3) (mat i 4) (mat i 5)
        (ident 3) (ident 3) (ds i) :=
  by unfold isSmith; decide +kernel

private def smooth (i : I) (l : K i) : Prop :=
  l ^ 4 ≠ 4 ^ 4

private instance instSmooth (i : I) (l : K i) : Decidable (smooth i l) := by
  unfold smooth; infer_instance

private def pointMatrix (i : I) : Matrix J (Fin (p i)) ℤ := fun r c =>
  if smooth i (c.val : K i) then (dist i r (c.val : K i) : ℤ) else 0

private lemma coef :
    ∀ i : I,
      ∀ r : J,
        ∀ c : Fin (p i),
          decide (value (fun j => if j = c then 1 else 0) (G i r) = pointMatrix i r c) =
            true :=
  by decide +kernel

private lemma distinguishes :
    ∀ i : I,
      (univ.filter
            (fun l : K i =>
              smooth i l ∧ Function.Injective (fun r : J => dist i r l))).card =
        (![0, 9, 13, 16] : I → ℕ) i :=
  by decide +kernel

private def equation (i : I) (t x : T i) (l : K i) : Prop :=
  (char i (t 0) * (char i (x 0)) ^ 4 + char i (t 1) * (char i (x 1)) ^ 4 +
        char i (t 2) * (char i (x 2)) ^ 4 +
      char i (-tot i t)) =
    l * char i (x 0) * char i (x 1) * char i (x 2)

private instance instPointEq (i : I) (t x : T i) (l : K i) :
    Decidable (equation i t x l) := by unfold equation; infer_instance

private lemma product (i : I) (u : T i) :
    char i (tot i u) = char i (u 0) * char i (u 1) * char i (u 2) := by
  rw [tot, (chars i).2.2.2, (chars i).2.2.2]

private lemma addTot (i : I) (x y : T i) : tot i (x + y) = tot i x + tot i y := by
  unfold tot; simp; ring

private lemma four (i : I) (x : E i) : char i (4 * x) = (char i x) ^ 4 := by
  rw [show (4 : E i) * x = x + x + x + x by ring, (chars i).2.2.2, (chars i).2.2.2,
    (chars i).2.2.2]
  ring

private lemma eqVal (i : I) (t x : T i) (l : K i) :
    equation i t x l ↔ val i (t + phi i x) = l := by
  have e (j : J) :
    char i ((t + phi i x) j) * char i (tot i x) = char i (t j) * (char i (x j)) ^ 4 := by
    rw [← (chars i).2.2.2]; change char i (t j + (4 * x j - tot i x) + tot i x) = _
    rw [show t j + (4 * x j - tot i x) + tot i x = t j + 4 * x j by ring, (chars i).2.2.2,
      four]
  have f : char i (-tot i (t + phi i x)) * char i (tot i x) = char i (-tot i t) := by
    rw [← (chars i).2.2.2, addTot, totalMap]; congr 1; ring
  rw [← mul_left_inj' ((chars i).1.2 (tot i x))]; unfold val; simp only [add_mul, e, f]
  rw [product]; unfold equation; rw [mul_assoc l, mul_assoc l]

private lemma lifted (i : I) (t : T i) (l : K i) :
    (univ.filter (fun x : T i => equation i t x l)).card = 16 * count i (cls i t) l := by
  let F := univ.filter (fun u : T i => val i u = l)
  have q :
    (univ.filter (fun x : T i => equation i t x l)) =
      univ.filter (fun x : T i => t + phi i x ∈ F) :=
    by ext x; simp [F, eqVal]
  rw [q, ← sum_card_fiberwise_eq_card_filter]; simp only [fiber]
  have equiv :
    F.filter (fun x => cls i t = cls i x) =
      univ.filter (fun x : T i => cls i x = cls i t ∧ val i x = l) :=
    by ext x; simp [F, eq_comm, and_comm]
  rw [← sum_filter, Finset.sum_const, equiv, nsmul_eq_mul, mul_comm]; rfl

private lemma quotient (i : I) :
    ∃ f : Vec 3 →+ (∀ j : J, ZMod (ds i j)),
      Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∃ a, pointMatrix i *ᵥ a = x := by
  have inj : Function.Injective (act (ident 3)) := by
    intro x y e
    simpa only [actId] using e
  have z := smithExact _ _ _ _ _ _ _ _ _ _ inj (cert i); simp only [actId] at z
  have h (x : Vec (p i)) : pointMatrix i *ᵥ x = act (G i) x := by
    funext j
    rw [Matrix.mulVec, dotProduct]; apply Eq.trans _ (valueTotal x _).symm
    apply sum_congr rfl; intro c _; rw [of_decide_eq_true (coef i j c)]
  exact ⟨_, z.1, fun x => by simp only [h]; exact z.2 x⟩

/-- **Integral point counts of quartic mirror twists.**
For $p=5,13,17,29$ use a primitive generator $g=2,2,3,2$ respectively.
For $u_i\in\mathbf F_p^\times$ impose $u_1u_2u_3u_4=1$ and
$u_1+u_2+u_3+u_4=\lambda$; the sum may be zero. Reduce the four
exponents modulo four and identify simultaneous translations. The sixteen
classes form three permutation orbits of sizes one, twelve and three:
all residues equal; one repeated residue and its two neighbors; or two
opposite residues each repeated twice. Write $n_j(\lambda)$ for the count
in one class of the $j$th orbit. For $\prod_i t_i=1$ in that class,
$$t_1x^4+t_2y^4+t_3z^4+t_4=\lambda xyz,\qquad xyz\ne0,$$
has $16n_j(\lambda)$ solutions: every point of that class has sixteen lifts.

For $\lambda^4\ne4^4$ take the integral span of
$\begin{pmatrix}n_1(\lambda)\\n_2(\lambda)\\n_3(\lambda)\end{pmatrix}$.
Its quotient in $\mathbf Z^3$ is $\mathbf Z^2\oplus C_4$ at five, and
$C_2\oplus C_{52}$, $C_2\oplus C_{34}$ and $C_2\oplus C_{58}$ at thirteen,
seventeen and twenty-nine, where $C_d=\mathbf Z/d$. The numbers of smooth
parameters at which the three counts are pairwise different are $0,9,13,16$.

Source: Daqing Wan,
[Zeta Functions of Toric Calabi-Yau Hypersurfaces](https://swc-math.github.io/aws/2004/04WanNotes.pdf#page=8),
5 March 2004, §1.8, Proposition 1.18, printed pp. 7–8. The quartic monomial quotient is the
input. The twisted counts, their integral spans and separation are derived here. -/
public theorem integral_point_count_lattices_for_quartic_mirror_twists_at_four_primes
    (i : Fin 4) :
    let p := (![4, 12, 16, 28] : Fin 4 → ℕ) i + 1
    let m := (![3, 11, 15, 27] : Fin 4 → ℕ) i + 1
    let K := ZMod p
    let E := ZMod m
    let J := Fin 3
    let T := J → E
    let C := ZMod 4 × ZMod 4
    let g : K := (![(2 : ℕ), 2, 3, 2] : Fin 4 → ℕ) i
    let χ (x : E) : K := g ^ x.val
    let s (x : T) : E := x 0 + x 1 + x 2
    let v (x : T) : K := χ (x 0) + χ (x 1) + χ (x 2) + χ (-s x)
    let f := ZMod.castHom (show 4 ∣ m by fin_cases i <;> decide) (ZMod 4)
    let c (x : T) : C := (f (x 0 + s x), f (x 1 + s x))
    let tag (u : C) : J :=
      if u = 0 then 0 else if u.1.val % 2 = 0 ∧ u.2.val % 2 = 0 then 2 else 1
    let h (u : C) : Fin 4 → ZMod 4 := ![u.1, u.2, -(u.1 + u.2), 0]
    let phi (x : T) : T := fun j => 4 * x j - s x
    let eq (t x : T) (l : K) : Prop :=
      χ (t 0) * (χ (x 0)) ^ 4 + χ (t 1) * (χ (x 1)) ^ 4 + χ (t 2) * (χ (x 2)) ^ 4 +
          χ (-s t) =
        l * χ (x 0) * χ (x 1) * χ (x 2)
    let ds : J → ℕ :=
      (![![4, 0, 0], ![1, 2, 52], ![1, 2, 34], ![1, 2, 58]] : Fin 4 → J → ℕ) i
    (χ 0 = 1 ∧ ∀ x : E, χ x ≠ 0) ∧
      Function.Injective χ ∧
        (∀ y : K, y ≠ 0 → ∃ x : E, χ x = y) ∧
          Function.Surjective c ∧
            (∀ u w : C,
                (∃ b : ZMod 4, (List.ofFn (fun j => h u j + b)).Perm (List.ofFn (h w))) ↔
                  tag u = tag w) ∧
              (∀ k : J,
                  (univ.filter (fun u : C => tag u = k)).card = (![1, 12, 3] : J → ℕ) k) ∧
                (∀ t u : T,
                    (univ.filter (fun x : T => t + phi x = u)).card =
                      if c t = c u then 16 else 0) ∧
                  ∃ N : J → K → ℕ,
                    (∀ u : C,
                        ∀ l : K,
                          (univ.filter (fun x : T => c x = u ∧ v x = l)).card =
                            N (tag u) l) ∧
                      (∀ t : T,
                          ∀ l : K,
                            (univ.filter (fun x : T => eq t x l)).card =
                              16 * N (tag (c t)) l) ∧
                        (∃ f : (J → ℤ) →+ (∀ j : J, ZMod (ds j)),
                            Function.Surjective f ∧
                              ∀ x,
                                f x = 0 ↔
                                  ∃ a : Fin p → ℤ,
                                    (fun (j : J) (k : Fin p) =>
                                          if (k.val : K) ^ 4 ≠ 4 ^ 4 then
                                            (N j (k.val : K) : ℤ)
                                          else 0) *ᵥ
                                        a =
                                      x) ∧
                          (univ.filter
                                (fun l : K =>
                                  l ^ 4 ≠ 4 ^ 4 ∧
                                    Function.Injective (fun j : J => N j l))).card =
                            (![0, 9, 13, 16] : Fin 4 → ℕ) i := by
  intro p m K E J T C g χ s v f c tag h phi eq ds
  exact
    ⟨(chars i).1, (chars i).2.1, (chars i).2.2.1, fun u => ⟨twist i u, ontoC i u⟩,
      orbitTypes, orbitSizes, fiber i, dist i, countEq i, fun t l =>
      (lifted i t l).trans (congrArg (16 * ·) (countEq i _ _)), quotient i,
      distinguishes i⟩


end QuarticMirrorTwistLattices
