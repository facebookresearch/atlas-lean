/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Torsor.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

section

namespace MetaMathlibExt

/-- Rotation of a tuple by `k` positions (forward shift of indices). -/
private def rotShift (G : Type*) (n : ℕ) [NeZero n]
    (k : ZMod n) (x : Fin n → G) : Fin n → G :=
  fun i => x ⟨(i.val + k.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Modular arithmetic helper for shift composition. -/
private lemma mod_add_wrap (i a b n : ℕ) : (i + (a + b) % n) % n = ((i + a) % n + b) % n := by
  have e1 : (i + (a + b) % n) % n = (i + (a + b)) % n := by
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have e2 : ((i + a) % n + b) % n = ((i + a) + b) % n := by
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hassoc : i + (a + b) = (i + a) + b := by ring
  rw [e1, e2, hassoc]

private lemma rotShift_zero (G : Type*)
    (n : ℕ) [NeZero n] (x : Fin n → G) : rotShift G n 0 x = x := by
  funext i
  have hval : (i.val + (0 : ZMod n).val) % n = i.val := by
    rw [ZMod.val_zero, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  change x ⟨(i.val + (0 : ZMod n).val) % n, _⟩ = x i
  exact congrArg x (Fin.ext hval)

private lemma rotShift_add (G : Type*)
    (n : ℕ) [NeZero n] (k l : ZMod n) (x : Fin n → G) :
    rotShift G n (k + l) x = rotShift G n k (rotShift G n l x) := by
  funext i
  have hval : (i.val + (k + l).val) % n
      = (((i.val + k.val) % n) + l.val) % n := by
    rw [ZMod.val_add]
    exact mod_add_wrap i.val k.val l.val n
  change x ⟨(i.val + (k + l).val) % n, _⟩
    = x ⟨(((i.val + k.val) % n) + l.val) % n, _⟩
  exact congrArg x (Fin.ext hval)

/-- For a tuple `x` over a type `G`, of length `n` with `[NeZero n]`, and `k : ZMod n`, the list of
the rotated tuple is the list of `x` rotated by `k.val`. -/
private lemma rotShift_list_eq (G : Type*)
    (n : ℕ) [NeZero n] (k : ZMod n) (x : Fin n → G) :
    List.ofFn (rotShift G n k x) = (List.ofFn x).rotate k.val :=
  List.ext_getElem (by simp) fun j _ _ => by simp [rotShift, List.getElem_rotate]

/-- The rotation action as a function on identity-product tuples. -/
private def rotVAddFun (G : Type*) [Group G] (n : ℕ) [NeZero n]
    (k : ZMod n) (x : {x : Fin n → G // (List.ofFn x).prod = 1}) :
    {x : Fin n → G // (List.ofFn x).prod = 1} :=
  ⟨rotShift G n k x.val, by
    rw [rotShift_list_eq]
    exact List.prod_rotate_eq_one_of_prod_eq_one x.prop k.val⟩

private instance rotVAddInst (G : Type*) [Group G] (n : ℕ)
    [NeZero n] :
    VAdd (ZMod n) {x : Fin n → G // (List.ofFn x).prod = 1} :=
  ⟨rotVAddFun G n⟩

private instance rotAddSemigroupActionInst (G : Type*) [Group G]
    (n : ℕ) [NeZero n] :
    AddSemigroupAction (ZMod n) {x : Fin n → G // (List.ofFn x).prod = 1} where
  add_vadd := fun k l x => Subtype.ext (rotShift_add G n k l x.val)

private instance rotAddActionInst (G : Type*) [Group G]
    (n : ℕ) [NeZero n] :
    AddAction (ZMod n) {x : Fin n → G // (List.ofFn x).prod = 1} where
  zero_vadd := fun x => Subtype.ext (rotShift_zero G n x.val)

private instance rotFintype (G : Type*) [Group G] [Fintype G] [DecidableEq G] (n : ℕ) :
    Fintype {x : Fin n → G // (List.ofFn x).prod = 1} := by
  classical
  exact Subtype.fintype _

private instance rotFixedByFintype (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (n : ℕ) [NeZero n] (k : ZMod n) :
    Fintype ↥(AddAction.fixedBy {x : Fin n → G // (List.ofFn x).prod = 1} k) := by
  classical
  exact Subtype.fintype _

private noncomputable instance rotQuotFintype (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (n : ℕ) [NeZero n] :
    Fintype (Quotient (AddAction.orbitRel (ZMod n)
      {x : Fin n → G // (List.ofFn x).prod = 1})) := by
  classical
  exact Quotient.fintype _

/-- For a group `G`, a length `n` with `[NeZero n]`, and an identity-product tuple `x`, the explicit
set of cyclic shifts of `x` used by the theorem statement is the rotation orbit of `x`, viewed in
`Fin n → G`. -/
private lemma shifts_eq_image_orbit (G : Type*) [Group G]
    (n : ℕ) [NeZero n]
    (x : {x : Fin n → G // (List.ofFn x).prod = 1}) :
    {y : Fin n → G | ∃ m : ℕ, m < n ∧
        ∀ i : Fin n, y i = x.val ⟨(i.val + m) % n, Nat.mod_lt _ (NeZero.pos n)⟩}
      = Subtype.val '' AddAction.orbit (ZMod n) x := by
  ext y
  constructor
  · rintro ⟨m, hm, h⟩
    refine ⟨(m : ZMod n) +ᵥ x, ⟨m, rfl⟩, funext fun i => ?_⟩
    rw [h i]
    change x.val ⟨(i.val + (m : ZMod n).val) % n, _⟩ = _
    simp only [ZMod.val_natCast_of_lt hm]
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k.val, ZMod.val_lt k, fun _ => rfl⟩

/-- Shifting by a multiple of `d` preserves the mod-`d` class, through a mod-`n` wrap. -/
private lemma mod_shift_eq (i k d n : ℕ) (hdvd_n : d ∣ n) (hdvd_k : d ∣ k) :
    ((i + k) % n) % d = i % d := by
  rw [Nat.mod_mod_of_dvd _ hdvd_n]
  have hk0 : k % d = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd_k
  conv_lhs => rw [Nat.add_mod, hk0, Nat.add_zero, Nat.mod_mod]

/-- Bézout: the gcd is a multiple of `k` in `ZMod n`. -/
private lemma bezout_eq (n : ℕ) [NeZero n] (k : ZMod n) :
    ((Nat.gcd n k.val : ℕ) : ZMod n)
      = ((Nat.gcdB n k.val : ℤ) : ZMod n) * k := by
  have h := Nat.gcd_eq_gcd_ab n k.val
  have h2 := congrArg (fun z : ℤ => (z : ZMod n)) h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, zero_add] at h2
  rw [ZMod.natCast_zmod_val] at h2
  exact h2.trans (mul_comm _ _)

/-- A tuple fixed under single `c`-steps is fixed under any number of steps. -/
private lemma iter_fixed (G : Type*)
    (n : ℕ) [NeZero n] (c : ℕ) (x : Fin n → G)
    (hfix : ∀ j : Fin n, x ⟨(j.val + c) % n, Nat.mod_lt _ (NeZero.pos n)⟩ = x j)
    (t u : ℕ) (hu : u < n) :
    x ⟨(u + t * c) % n, Nat.mod_lt _ (NeZero.pos n)⟩ = x ⟨u, hu⟩ := by
  induction t with
  | zero =>
    have key0 : (u + 0 * c) % n = u := by
      rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hu]
    exact congrArg x (Fin.ext key0)
  | succ t ih =>
    have hstep : (u + (t * c + c)) % n = ((u + t * c) % n + c) % n := by
      have e : ((u + t * c) % n + c) % n = ((u + t * c) + c) % n := by
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hassoc : u + (t * c + c) = (u + t * c) + c := by ring
      rw [e, hassoc]
    have htc : (t + 1) * c = t * c + c := by ring
    have key : (u + (t + 1) * c) % n = ((u + t * c) % n + c) % n := by
      rw [htc]; exact hstep
    calc x ⟨(u + (t + 1) * c) % n, Nat.mod_lt _ (NeZero.pos n)⟩
        = x ⟨((u + t * c) % n + c) % n, Nat.mod_lt _ (NeZero.pos n)⟩ :=
          congrArg x (Fin.ext key)
      _ = x ⟨(u + t * c) % n, Nat.mod_lt _ (NeZero.pos n)⟩ :=
          hfix ⟨(u + t * c) % n, Nat.mod_lt _ (NeZero.pos n)⟩
      _ = x ⟨u, hu⟩ := ih

/-- A tuple fixed under `k`-shifts is determined by its values on `0 .. d-1`. -/
private lemma path_lemma (G : Type*)
    (n : ℕ) [NeZero n] (k : ZMod n) (x : Fin n → G)
    (hfix : ∀ j : Fin n, x ⟨(j.val + k.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩
      = x j) :
    ∀ i : Fin n, x i = x ⟨i.val % Nat.gcd n k.val,
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.gcd_pos_of_pos_left _ (NeZero.pos n)))
        (Nat.gcd_le_left _ (NeZero.pos n))⟩ := by
  have hnpos : 0 < n := NeZero.pos n
  set dd := Nat.gcd n k.val with hdd
  have hddpos : 0 < dd := Nat.gcd_pos_of_pos_left _ hnpos
  have hddle : dd ≤ n := Nat.gcd_le_left _ hnpos
  have hbez : ((dd : ℕ) : ZMod n) = ((Nat.gcdB n k.val : ℤ) : ZMod n) * k := by
    rw [hdd]
    exact bezout_eq n k
  intro i
  have hj0lt : i.val % dd < n :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hddpos) hddle
  set s : ZMod n := ((i.val / dd : ℕ) : ZMod n) * ((Nat.gcdB n k.val : ℤ) : ZMod n)
    with hs
  have hclaim : ((i.val : ℕ) : ZMod n)
      = ((i.val % dd : ℕ) : ZMod n) + s * k := by
    have hdecomp : i.val = i.val % dd + dd * (i.val / dd) := by
      have h := Nat.mod_add_div i.val dd
      omega
    conv_lhs => rw [hdecomp]
    push_cast
    rw [hbez, hs]
    ring
  have hstep := iter_fixed G n k.val x hfix s.val (i.val % dd) hj0lt
  have hXcast : (i.val % dd + s.val * k.val) % n = i.val := by
    have h1 : ((((i.val % dd + s.val * k.val) % n : ℕ))) = ((i.val : ℕ) : ZMod n) := by
      have h1a : ((((i.val % dd + s.val * k.val) % n : ℕ)) : ZMod n)
          = ((i.val % dd : ℕ) : ZMod n) + s * k := by
        rw [ZMod.natCast_mod]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [h1a]
      exact hclaim.symm
    have hv1 := ZMod.val_natCast_of_lt (Nat.mod_lt _ hnpos :
      (i.val % dd + s.val * k.val) % n < n)
    have hv2 := ZMod.val_natCast_of_lt i.isLt
    have hcon := congrArg ZMod.val h1
    rwa [hv1, hv2] at hcon
  have hfin : (⟨(i.val % dd + s.val * k.val) % n,
      Nat.mod_lt _ hnpos⟩ : Fin n) = ⟨i.val, i.isLt⟩ := Fin.ext hXcast
  rw [hfin] at hstep
  exact hstep

/-- Any transversal tuple is fixed under `k`-shifts. -/
private lemma transversal_fixed (G : Type*)
    (n : ℕ) (k : ZMod n) (d : ℕ) (hd : 0 < d)
    (hdvd_n : d ∣ n) (hdvd_k : d ∣ k.val) (a : Fin d → G) :
    ∀ i : Fin n, a ⟨((i.val + k.val) % n) % d, Nat.mod_lt _ hd⟩
      = a ⟨i.val % d, Nat.mod_lt _ hd⟩ := by
  intro i
  exact congrArg a (Fin.ext (mod_shift_eq i.val k.val d n hdvd_n hdvd_k))

/-- Product over a periodic tuple equals a power. -/
private lemma block_prod (G : Type*) [Group G]
    (d : ℕ) (hd : 0 < d) (e : ℕ) (a : Fin d → G) :
    ∀ (n : ℕ) (x : Fin n → G), e * d = n →
    (∀ i, x i = a ⟨i.val % d, Nat.mod_lt _ hd⟩) →
    (List.ofFn x).prod = ((List.ofFn a).prod) ^ e := by
  rintro _ x rfl h
  obtain rfl : x = Fin.repeat e a := funext h
  simp [List.prod_flatten]

/-- Counting tuples by their product: fibers over roots of unity. -/
private lemma fiber_count (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (d e : ℕ) (hd : 0 < d) :
    Fintype.card {a : Fin d → G // ((List.ofFn a).prod) ^ e = 1}
    = (Fintype.card G) ^ (d - 1) * Fintype.card {g : G // g ^ e = 1} := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  -- Replace the head by the total product, leaving the tail unrestricted.
  let prodTail : (Fin (d + 1) → G) ≃ G × (Fin d → G) :=
    (Fin.consEquiv fun _ => G).symm.trans
      (Equiv.prodCongrLeft fun t => Equiv.mulRight (List.ofFn t).prod)
  calc
    _ = Fintype.card ({g : G // g ^ e = 1} × (Fin d → G)) := by
      refine Fintype.card_congr
        ((prodTail.subtypeEquiv ?_).trans Equiv.prodSubtypeFstEquivSubtypeProd)
      intro a
      rw [List.ofFn_succ, List.prod_cons]
      rfl
    _ = _ := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.succ_sub_one, mul_comm]

/-- Fixed points of a rotation are transversal tuples with constrained product. -/
private def fixedBy_equiv_gcd (G : Type*) [Group G]
    (n : ℕ) [NeZero n] (k : ZMod n) :
    ↥(AddAction.fixedBy {x : Fin n → G // (List.ofFn x).prod = 1} k)
    ≃ {a : Fin (Nat.gcd n k.val) → G //
      ((List.ofFn a).prod) ^ (n / Nat.gcd n k.val) = 1} := by
  classical
  have hnpos : 0 < n := NeZero.pos n
  have hddpos : 0 < Nat.gcd n k.val := Nat.gcd_pos_of_pos_left _ hnpos
  have hddvd_n : Nat.gcd n k.val ∣ n := Nat.gcd_dvd_left _ _
  have hddvd_k : Nat.gcd n k.val ∣ k.val := Nat.gcd_dvd_right _ _
  have hdn : Nat.gcd n k.val ≤ n := Nat.gcd_le_left _ hnpos
  have hnde : n / Nat.gcd n k.val * Nat.gcd n k.val = n :=
    Nat.div_mul_cancel hddvd_n
  refine ⟨?toFun, ?invFun, ?left_inv, ?right_inv⟩
  · refine fun x => ⟨fun j => x.val.val ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdn⟩,
      ?_⟩
    have hfix : ∀ j : Fin n,
        x.val.val ⟨(j.val + k.val) % n, Nat.mod_lt _ hnpos⟩ = x.val.val j := by
      have hkeq : k +ᵥ x.val = x.val := x.prop
      exact fun j => congrFun (congrArg Subtype.val hkeq) j
    have hshape : ∀ i : Fin n, x.val.val i
        = (fun j : Fin (Nat.gcd n k.val) =>
          x.val.val ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdn⟩)
          ⟨i.val % Nat.gcd n k.val, Nat.mod_lt _ hddpos⟩ := by
      intro i
      change x.val.val i = x.val.val ⟨(i.val % Nat.gcd n k.val : ℕ), _⟩
      exact path_lemma G n k x.val.val hfix i
    have hblock := block_prod G (Nat.gcd n k.val) hddpos (n / Nat.gcd n k.val)
      (fun j : Fin (Nat.gcd n k.val) =>
        x.val.val ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdn⟩)
      n x.val.val hnde hshape
    rw [← hblock]
    exact x.val.prop
  · refine fun a => ⟨⟨fun i : Fin n =>
      a.val ⟨i.val % Nat.gcd n k.val, Nat.mod_lt _ hddpos⟩, ?_⟩, ?_⟩
    · have hshape2 : ∀ i : Fin n,
          (fun i : Fin n => a.val ⟨i.val % Nat.gcd n k.val, Nat.mod_lt _ hddpos⟩)
            i = a.val ⟨i.val % Nat.gcd n k.val, Nat.mod_lt _ hddpos⟩ :=
        fun i => rfl
      have hblock2 := block_prod G _ hddpos _ a.val n _ hnde hshape2
      rw [hblock2]
      exact a.prop
    · apply Subtype.ext
      funext i
      change a.val ⟨((i.val + k.val) % n) % Nat.gcd n k.val, _⟩
        = a.val ⟨i.val % Nat.gcd n k.val, _⟩
      exact congrArg a.val
        (Fin.ext (mod_shift_eq i.val k.val _ n hddvd_n hddvd_k))
  · intro x
    have hfix : ∀ j : Fin n,
        x.val.val ⟨(j.val + k.val) % n, Nat.mod_lt _ hnpos⟩ = x.val.val j := by
      have hkeq : k +ᵥ x.val = x.val := x.prop
      exact fun j => congrFun (congrArg Subtype.val hkeq) j
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change x.val.val ⟨(i.val % Nat.gcd n k.val : ℕ), _⟩ = x.val.val i
    exact (path_lemma G n k x.val.val hfix i).symm
  · intro a
    apply Subtype.ext
    funext j
    change ((fun j : Fin (Nat.gcd n k.val) => (fun i : Fin n =>
      a.val ⟨i.val % Nat.gcd n k.val, Nat.mod_lt _ hddpos⟩)
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt hdn⟩)) j = a.val j
    have hmod : j.val % Nat.gcd n k.val = j.val := Nat.mod_eq_of_lt j.isLt
    change a.val ⟨j.val % Nat.gcd n k.val, _⟩ = a.val j
    exact congrArg a.val (Fin.ext hmod)

/-- Fixed-point count for a rotation. -/
private lemma card_fixedBy (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (n : ℕ) [NeZero n] (k : ZMod n) :
    Fintype.card ↥(AddAction.fixedBy {x : Fin n → G // (List.ofFn x).prod = 1} k)
    = (Fintype.card G) ^ (n / addOrderOf k - 1)
      * Fintype.card {g : G // g ^ addOrderOf k = 1} := by
  classical
  have hddvd_n : Nat.gcd n k.val ∣ n := Nat.gcd_dvd_left _ _
  have hn0 : n ≠ 0 := (NeZero.pos n).ne'
  have he : addOrderOf k = n / Nat.gcd n k.val := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.addOrderOf_coe k.val hn0
  have hde : n / addOrderOf k = Nat.gcd n k.val := by
    rw [he, Nat.div_div_self hddvd_n hn0]
  rw [hde, he, Fintype.card_congr (fixedBy_equiv_gcd G n k)]
  exact fiber_count G _ _ (Nat.gcd_pos_of_pos_left _ (NeZero.pos n))

/-- **Counting necklaces with identity product.** Let $G$ be a finite group and $n \ge 1$. For an
$n$-tuple $x = (x_0, \dots, x_{n-1}) \in G^n$ let its necklace be the set of its $n$ cyclic
rotations $(x_m, x_{m+1}, \dots, x_{m+n-1})$, $0 \le m < n$, with indices taken mod $n$. Then the
number of necklaces of tuples $x$ with $x_0 x_1 \cdots x_{n-1} = 1$ is
$$\frac{1}{n} \sum_{d \mid n} \varphi(n/d) \, r_{n/d}(G) \, |G|^{d-1},$$
where $\varphi$ is Euler's totient function and $r_k(G)$ is the number of $g \in G$ with
$g^k = 1$.

Source: Darij Grinberg and Peter Mao, "Necklaces over a Group with Identity Product,"
Journal of Integer Sequences 29 (2026), Article 26.4.6, Theorem 1 (`thm.main`), lines 186–195,
<https://cs.uwaterloo.ca/journals/JIS/VOL29/Grinberg/grinberg2.tex>. Identity-product tuples,
divisor-count notation, and necklaces defined at lines 140–180.

Proves `Wanted` entry `identity_product_necklace_count`.
-/
theorem identity_product_necklace_count (G : Type*) [Group G] [Fintype G]
  [DecidableEq G] (n : ℕ) (hn : 0 < n) :
  (Set.ncard
  { O : Set (Fin n → G) | ∃ x : Fin n → G, (List.ofFn x).prod = 1 ∧ O =
  { y | ∃ m : ℕ, m < n ∧ ∀ i : Fin n, y i = x ⟨(i.val + m) % n, Nat.mod_lt _ hn⟩ } } : ℚ) =
  (1 / (n : ℚ)) * Finset.sum (Nat.divisors n)
  (fun d => (Nat.totient (n / d) : ℚ) * (Fintype.card { g : G // g ^ (n / d) = 1 } : ℚ) *
  ((Fintype.card G : ℚ) ^ (d - 1))) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hSeq : {O : Set (Fin n → G) | ∃ x : Fin n → G, (List.ofFn x).prod = 1 ∧
        O = {y | ∃ m : ℕ, m < n ∧ ∀ i : Fin n,
          y i = x ⟨(i.val + m) % n, Nat.mod_lt _ hn⟩}}
      = Set.range (Set.image Subtype.val ∘ AddAction.orbitRel.Quotient.orbit (G := ZMod n)
          (α := {x : Fin n → G // (List.ofFn x).prod = 1})) := by
    ext O
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Quotient.mk'' ⟨x, hx⟩, (shifts_eq_image_orbit G n ⟨x, hx⟩).symm⟩
    · rintro ⟨q, rfl⟩
      induction q using Quotient.inductionOn' with
      | h x => exact ⟨x.val, x.prop, (shifts_eq_image_orbit G n x).symm⟩
  rw [hSeq, Set.ncard_range_of_injective
    (Subtype.val_injective.image_injective.comp AddAction.orbitRel.Quotient.orbit_injective),
    Nat.card_eq_fintype_card]
  have hBurn := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup
    (ZMod n) {x : Fin n → G // (List.ofFn x).prod = 1}
  rw [ZMod.card n] at hBurn
  have hmaps : ∀ k ∈ (Finset.univ : Finset (ZMod n)),
      addOrderOf k ∈ Nat.divisors n := by
    intro k _
    have hcd : addOrderOf k ∣ Fintype.card (ZMod n) := addOrderOf_dvd_card
    rw [ZMod.card n] at hcd
    exact Nat.mem_divisors.mpr ⟨hcd, hn.ne'⟩
  have hfib : ∀ e ∈ Nat.divisors n,
      (Finset.univ.filter (fun k : ZMod n => addOrderOf k = e)).card
        = e.totient := by
    intro e he
    have hdd : e ∣ n := (Nat.mem_divisors.mp he).1
    have hdiv : e ∣ Fintype.card (ZMod n) := by rwa [ZMod.card n]
    exact IsAddCyclic.card_addOrderOf_eq_totient hdiv
  have hgroup : (Finset.sum Finset.univ (fun k : ZMod n => Fintype.card
        ↥(AddAction.fixedBy {x : Fin n → G // (List.ofFn x).prod = 1} k)))
      = Finset.sum (Nat.divisors n) (fun e => (e.totient
        * Fintype.card {g : G // g ^ e = 1} * (Fintype.card G) ^ (n / e - 1))) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun k => Fintype.card ↥(AddAction.fixedBy
        {x : Fin n → G // (List.ofFn x).prod = 1} k))]
    refine Finset.sum_congr rfl (fun e he => ?_)
    have hinner : ∀ k ∈ Finset.univ.filter (fun k : ZMod n => addOrderOf k = e),
        Fintype.card ↥(AddAction.fixedBy
          {x : Fin n → G // (List.ofFn x).prod = 1} k)
        = (Fintype.card G) ^ (n / e - 1)
          * Fintype.card {g : G // g ^ e = 1} := by
      intro k hk
      have hke : addOrderOf k = e := (Finset.mem_filter.mp hk).2
      rw [card_fixedBy G n k, hke]
    rw [Finset.sum_congr rfl (fun k hk => hinner k hk), Finset.sum_const,
      hfib e he]
    simp only [nsmul_eq_mul, Nat.cast_id]
    ring
  have hreindex : (Finset.sum (Nat.divisors n) (fun e => (e.totient
        * Fintype.card {g : G // g ^ e = 1} * (Fintype.card G) ^ (n / e - 1))))
      = Finset.sum (Nat.divisors n) (fun d => ((Nat.totient (n / d))
        * Fintype.card {g : G // g ^ (n / d) = 1} * (Fintype.card G) ^ (d - 1))) := by
    rw [← Nat.sum_div_divisors]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn.ne']
  have hQcard : Fintype.card (Quotient (AddAction.orbitRel (ZMod n)
        {x : Fin n → G // (List.ofFn x).prod = 1})) * n
      = Finset.sum (Nat.divisors n) (fun d => ((Nat.totient (n / d))
        * Fintype.card {g : G // g ^ (n / d) = 1} * (Fintype.card G) ^ (d - 1))) := by
    rw [← hBurn, hgroup, hreindex]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : ((Fintype.card (Quotient (AddAction.orbitRel (ZMod n)
        {x : Fin n → G // (List.ofFn x).prod = 1})) : ℚ) * (n : ℚ))
      = Finset.sum (Nat.divisors n) (fun d => ((Nat.totient (n / d) : ℚ)
        * (Fintype.card {g : G // g ^ (n / d) = 1} : ℚ)
        * ((Fintype.card G : ℚ) ^ (d - 1)))) := by
    have h := congrArg (Nat.cast (R := ℚ)) hQcard
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sum] using h
  calc ((Fintype.card (Quotient (AddAction.orbitRel (ZMod n)
        {x : Fin n → G // (List.ofFn x).prod = 1})) : ℚ))
      = (((Fintype.card (Quotient (AddAction.orbitRel (ZMod n)
        {x : Fin n → G // (List.ofFn x).prod = 1})) : ℚ) * (n : ℚ)) / (n : ℚ)) := by
        field_simp
    _ = _ := by rw [hc]; ring

end MetaMathlibExt

end
