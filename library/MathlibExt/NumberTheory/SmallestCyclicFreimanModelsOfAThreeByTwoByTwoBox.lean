/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # The smallest cyclic Freiman models of a three-by-two-by-two box -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def addB (a b : Fin 3 × Fin 2 × Fin 2) : Fin 5 × Fin 3 × Fin 3 :=
  (⟨a.1.val + b.1.val, by omega⟩, ⟨a.2.1.val + b.2.1.val, by omega⟩,
    ⟨a.2.2.val + b.2.2.val, by omega⟩)

private def iso (m : ℕ) (f : (Fin 3 × Fin 2 × Fin 2) → ZMod m) : Prop :=
  ∀ a b c d, addB a b = addB c d ↔ f a + f b = f c + f d

private def form (m : ℕ) (t x y z : ZMod m) (a : Fin 3 × Fin 2 × Fin 2) : ZMod m :=
  t + a.1.val * x + a.2.1.val * y + a.2.2.val * z

private def forms : Finset (ℕ × ℕ × ℕ) :=
  {(1, 5, 15), (3, 1, 15), (3, 5, 15), (9, 1, 3), (9, 1, 15), (9, 3, 5), (9, 5, 15)}

private def fits (x y z : ZMod 45) : Prop :=
  let i := x.val.gcd 45;
  let j := y.val.gcd 45;
  let k := z.val.gcd 45;
  (i, j, k) ∈ forms ∨ (i, k, j) ∈ forms

private abbrev B :=
  Fin 3 × Fin 2 × Fin 2

private abbrev Q :=
  Fin 5 × Fin 3 × Fin 3

private def sumForm {m : ℕ} (x y z : ZMod m) (a : Q) :=
  (a.1.val : ZMod m) * x + a.2.1.val * y + a.2.2.val * z

private theorem addForm {m : ℕ} (t x y z : ZMod m) (a b : B) :
    form m t x y z a + form m t x y z b = 2 * t + sumForm x y z (addB a b) := by
  simp [form, sumForm, addB]; ring

private theorem equivI {m : ℕ} (t x y z : ZMod m) :
    iso m (form m t x y z) ↔ Function.Injective (sumForm x y z) := by
  have all : ∀ p : Q, ∃ a b : B, addB a b = p := by decide +kernel
  constructor
  · intro h p q e; obtain ⟨a, b, rfl⟩ := all p; obtain ⟨c, d, rfl⟩ := all q;
    apply (h _ _ _ _).mpr; rw [addForm, addForm, e]
  · intro h a b c d; rw [addForm, addForm, add_right_inj]; exact h.eq_iff.symm

private theorem affine {m : ℕ} (f : B → ZMod m) (h : iso m f) :
    ∃ t x y z : ZMod m, f = form m t x y z := by
  let t := f (0, 0, 0); let x := f (1, 0, 0) - t; let y := f (0, 1, 0) - t;
  let z := f (0, 0, 1) - t; refine ⟨t, x, y, z, ?_⟩
  have v000 : f (0, 0, 0) = t + (0 : ZMod m) * x + 0 * y + 0 * z := by
    dsimp [t, x, y, z]
    ring
  have v001 : f (0, 0, 1) = t + (0 : ZMod m) * x + 0 * y + 1 * z := by
    dsimp [t, x, y, z]
    ring
  have v010 : f (0, 1, 0) = t + (0 : ZMod m) * x + 1 * y + 0 * z := by
    dsimp [t, x, y, z]
    ring
  have v100 : f (1, 0, 0) = t + (1 : ZMod m) * x + 0 * y + 0 * z := by
    dsimp [t, x, y, z]
    ring
  have v011 : f (0, 1, 1) = t + (0 : ZMod m) * x + 1 * y + 1 * z := by
    have eq : f (0, 1, 1) + f (0, 0, 0) = f (0, 0, 1) + f (0, 1, 0) :=
      (h _ _ _ _).mp (by decide +kernel)
    linear_combination eq + v001 + v010 - v000
  have v101 : f (1, 0, 1) = t + (1 : ZMod m) * x + 0 * y + 1 * z := by
    have eq : f (1, 0, 1) + f (0, 0, 0) = f (0, 0, 1) + f (1, 0, 0) :=
      (h _ _ _ _).mp (by decide +kernel)
    linear_combination eq + v001 + v100 - v000
  have v110 : f (1, 1, 0) = t + (1 : ZMod m) * x + 1 * y + 0 * z := by
    have eq : f (1, 1, 0) + f (0, 0, 0) = f (0, 1, 0) + f (1, 0, 0) :=
      (h _ _ _ _).mp (by decide +kernel)
    linear_combination eq + v010 + v100 - v000
  have v200 : f (2, 0, 0) = t + (2 : ZMod m) * x + 0 * y + 0 * z := by
    have eq : f (2, 0, 0) + f (0, 0, 0) = f (1, 0, 0) + f (1, 0, 0) :=
      (h _ _ _ _).mp (by decide +kernel)
    linear_combination eq + v100 + v100 - v000
  have v111 : f (1, 1, 1) = t + (1 : ZMod m) * x + 1 * y + 1 * z := by
    have eq : f (1, 1, 1) + f (0, 0, 0) = f (0, 1, 1) + f (1, 0, 0) :=
      (h _ _ _ _).mp (by decide +kernel)
    linear_combination eq + v011 + v100 - v000
  have v201 : f (2, 0, 1) = t + (2 : ZMod m) * x + 0 * y + 1 * z := by
    have eq : f (2, 0, 1) + f (0, 0, 0) = f (1, 0, 1) + f (1, 0, 0) :=
      (h _ _ _ _).mp (by decide +kernel)
    linear_combination eq + v101 + v100 - v000
  have v210 : f (2, 1, 0) = t + (2 : ZMod m) * x + 1 * y + 0 * z := by
    have eq : f (2, 1, 0) + f (0, 0, 0) = f (1, 1, 0) + f (1, 0, 0) :=
      (h _ _ _ _).mp (by decide +kernel)
    linear_combination eq + v110 + v100 - v000
  have v211 : f (2, 1, 1) = t + (2 : ZMod m) * x + 1 * y + 1 * z := by
    have eq : f (2, 1, 1) + f (0, 0, 0) = f (1, 1, 1) + f (1, 0, 0) :=
      (h _ _ _ _).mp (by decide +kernel)
    linear_combination eq + v111 + v100 - v000
  funext a; obtain ⟨i, j, k⟩ := a; fin_cases i <;> fin_cases j <;> fin_cases k
  · simpa [form] using v000
  · simpa [form] using v001
  · simpa [form] using v010
  · simpa [form] using v011
  · simpa [form] using v100
  · simpa [form] using v101
  · simpa [form] using v110
  · simpa [form] using v111
  · simpa [form] using v200
  · simpa [form] using v201
  · simpa [form] using v210
  · simpa [form] using v211

private abbrev F :=
  ZMod 45

private abbrev Mask :=
  BitVec 45

private def has (b : Mask) (a : F) :=
  b.getLsbD a.val

private def rotate (v : Mask) (x : F) :=
  v.rotateLeft x.val

private theorem shift (v : Mask) (x t : F) : has (rotate v x) t = has v (t - x) := by
  unfold has rotate; rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt x.val_lt];
  split_ifs with h
  · have e : ∀ x t : F, t.val < x.val → 45 - x.val + t.val = (t - x).val := by decide +kernel
    rw [e _ _ h]
  · have e : ∀ x t : F, ¬t.val < x.val → t.val - x.val = (t - x).val := by decide +kernel
    rw [e _ _ h]; simp [t.val_lt]

private def expand (v : Mask) (x : F) :=
  v ||| rotate v x ||| rotate v (2 * x)

private theorem expandOK (v : Mask) (x t : F) :
    has (expand v x) t = true ↔ ∃ j : Fin 3, has v (t - j.val * x) = true := by
  have split (b c : Mask) : has (b ||| c) t = (has b t || has c t) := BitVec.getLsbD_or
  unfold expand; rw [split, split]; rw [shift, shift]; simp only [Bool.or_eq_true];
  constructor
  · rintro ((a | b) | c)
    · exact ⟨0, by simpa using a⟩
    · exact ⟨1, by simpa using b⟩
    · exact ⟨2, c⟩
  · rintro ⟨j, h⟩; fin_cases j
    · exact Or.inl (Or.inl (by simpa using h))
    · exact Or.inl (Or.inr (by simpa using h))
    · exact Or.inr h

private def baseMask (x : F) : Mask :=
  (![(BitVec.ofNat 45 1), (BitVec.ofNat 45 31), (BitVec.ofNat 45 341), (BitVec.ofNat 45 4681),
        (BitVec.ofNat 45 69905), (BitVec.ofNat 45 1082401), (BitVec.ofNat 45 17043521),
        (BitVec.ofNat 45 270549121), (BitVec.ofNat 45 4311810305),
        (BitVec.ofNat 45 68853957121), (BitVec.ofNat 45 1100586419201),
        (BitVec.ofNat 45 17600780175361), (BitVec.ofNat 45 68736258057),
        (BitVec.ofNat 45 549822931073), (BitVec.ofNat 45 4398314964993),
        (BitVec.ofNat 45 1073774593), (BitVec.ofNat 45 4295557129),
        (BitVec.ofNat 45 17188388929), (BitVec.ofNat 45 68853957121),
        (BitVec.ofNat 45 277025918977), (BitVec.ofNat 45 1133872447489),
        (BitVec.ofNat 45 4947804684289), (BitVec.ofNat 45 26388285358081),
        (BitVec.ofNat 45 25165831), (BitVec.ofNat 45 150995017), (BitVec.ofNat 45 1107297313),
        (BitVec.ofNat 45 8657059969), (BitVec.ofNat 45 68853957121),
        (BitVec.ofNat 45 550028445697), (BitVec.ofNat 45 4398650499073),
        (BitVec.ofNat 45 1073774593), (BitVec.ofNat 45 19327483913),
        (BitVec.ofNat 45 279173398593), (BitVec.ofNat 45 4406638543361),
        (BitVec.ofNat 45 17188261891), (BitVec.ofNat 45 34393325601),
        (BitVec.ofNat 45 68853957121), (BitVec.ofNat 45 137977929729),
        (BitVec.ofNat 45 277042298881), (BitVec.ofNat 45 558482063361),
        (BitVec.ofNat 45 1134978662401), (BitVec.ofNat 45 2345589014529),
        (BitVec.ofNat 45 5025111736321), (BitVec.ofNat 45 11682311045121),
        (BitVec.ofNat 45 32985348833281)] :
      Fin 45 → Mask)
    (Fin.ofNat 45 x.val)

private theorem maskVec (x y z t : F) :
    has (expand (expand (baseMask x) y) z) t = true ↔ ∃ p : Q, sumForm x y z p = t := by
  have b : ∀ x t : F, has (baseMask x) t = true ↔ ∃ i : Fin 5, (i.val : F) * x = t := by
    decide +kernel
  rw [expandOK]; constructor
  · rintro ⟨k, h⟩; obtain ⟨j, hj⟩ := (expandOK _ _ _).mp h; obtain ⟨i, hi⟩ := (b _ _).mp hj;
    refine ⟨(i, j, k), ?_⟩; change (i.val : F) * x + j.val * y + k.val * z = t;
    linear_combination hi
  · rintro ⟨⟨i, j, k⟩, h⟩; refine ⟨k, (expandOK _ _ _).mpr ⟨j, (b _ _).mpr ⟨i, ?_⟩⟩⟩;
    change (i.val : F) * x + j.val * y + k.val * z = t at h; linear_combination h

private theorem full (x y z : F) :
    Function.Injective (sumForm x y z) ↔
      expand (expand (baseMask x) y) z = BitVec.allOnes 45 := by
  have c : Fintype.card Q = Fintype.card F := by decide +kernel
  constructor
  · intro h; have sur := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h, c⟩).2;
    apply BitVec.eq_of_getLsbD_eq; intro i hi; let t : F := i;
    have e : t.val = i := ZMod.val_natCast_of_lt hi;
    rw [BitVec.getLsbD_allOnes, decide_eq_true hi, ← e]; exact (maskVec _ _ _ _).mpr (sur t)
  · intro h; apply ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, c⟩).1; intro t;
    apply (maskVec _ _ _ _).mp; rw [h];
    exact (BitVec.getLsbD_allOnes (v := 45) (i := t.val)).trans (decide_eq_true t.val_lt)

private instance fitsD (x y z : F) : Decidable (fits x y z) := by unfold fits; infer_instance

private def comp (x : F) (y z : F) :=
  decide (expand (expand (baseMask x) y) z = BitVec.allOnes 45 ↔ fits x y z)

private def typ (t : F) : Fin 6 :=
  (![0, 1, 1, 2, 1, 3, 2, 1, 1, 4, 3, 1, 2, 1, 1, 5, 1, 1, 4, 1, 3, 2, 1, 1, 2, 3, 1, 4, 1, 1,
        5, 1, 1, 2, 1, 3, 4, 1, 1, 2, 3, 1, 2, 1, 1] :
      Fin 45 → Fin 6)
    (Fin.ofNat 45 t.val)

private def repr : Fin 6 → F :=
  ![0, 1, 3, 5, 9, 15]

private def gval : Fin 6 → ℕ :=
  ![45, 1, 3, 5, 9, 15]

private def unitM (t : F) : F :=
  (![1, 1, 23, 1, 34, 1, 8, 13, 17, 1, 14, 41, 4, 7, 29, 1, 31, 8, 8, 19, 7, 13, 43, 2, 2, 2,
        26, 2, 37, 14, 2, 16, 38, 11, 4, 4, 4, 28, 32, 7, 8, 11, 14, 22, 44] :
      Fin 45 → F)
    (Fin.ofNat 45 t.val)

private def invM (t : F) : F :=
  (![1, 1, 2, 1, 4, 1, 17, 7, 8, 1, 29, 11, 34, 13, 14, 1, 16, 17, 17, 19, 13, 7, 22, 23, 23,
        23, 26, 23, 28, 29, 23, 31, 32, 41, 34, 34, 34, 37, 38, 13, 17, 41, 29, 43, 44] :
      Fin 45 → F)
    (Fin.ofNat 45 t.val)

private theorem rel (x y z : F) :
    Function.Injective (sumForm x y z) ↔
      Function.Injective (sumForm (unitM x * x) (unitM x * y) (unitM x * z)) := by
  have unit : unitM x * invM x = 1 := (by decide +kernel : ∀ x : F, unitM x * invM x = 1) x
  have u : IsUnit (unitM x) := ⟨⟨unitM x, invM x, unit, by rw [mul_comm]; exact unit⟩, rfl⟩
  have eq (q : Q) :
    sumForm (unitM x * x) (unitM x * y) (unitM x * z) q = unitM x * sumForm x y z q := by
    unfold sumForm; ring
  constructor
  · intro h a b e; rw [eq, eq, u.mul_right_inj] at e; exact h e
  · intro h a b e; apply h; rw [eq, eq, e]

private theorem ck0 : ∀ y z : F, comp 0 y z = true := by decide +kernel

private theorem ck1 : ∀ y z : F, comp 1 y z = true := by decide +kernel

private theorem ck2 : ∀ y z : F, comp 3 y z = true := by decide +kernel

private theorem ck3 : ∀ y z : F, comp 5 y z = true := by decide +kernel

private theorem ck4 : ∀ y z : F, comp 9 y z = true := by decide +kernel

private theorem ck5 : ∀ y z : F, comp 15 y z = true := by decide +kernel

private theorem cls (x y z : F) : Function.Injective (sumForm x y z) ↔ fits x y z := by
  have check (i : Fin 6) (y z : F) : comp (repr i) y z = true := by
    fin_cases i
    · exact ck0 y z
    · exact ck1 y z
    · exact ck2 y z
    · exact ck3 y z
    · exact ck4 y z
    · exact ck5 y z
  have equal : ∀ x : F, unitM x * x = repr (typ x) := by decide +kernel
  have keep : ∀ x t : F, (unitM x * t).val.gcd 45 = t.val.gcd 45 := by decide +kernel
  rw [rel x y z, full];
  have h :
    expand (expand (baseMask (unitM x * x)) (unitM x * y)) (unitM x * z) = BitVec.allOnes 45 ↔
      fits (unitM x * x) (unitM x * y) (unitM x * z) :=
    by rw [equal]; exact of_decide_eq_true (check (typ x) _ _)
  rw [h]; unfold fits; rw [keep, keep, keep]

private def goodT (a b c : Fin 6) : Prop :=
  (gval a, gval b, gval c) ∈ forms ∨ (gval a, gval c, gval b) ∈ forms

private instance dt (a b c : Fin 6) : Decidable (goodT a b c) := by
  unfold goodT
  infer_instance

private theorem fitEq (a b c : F) : fits a b c ↔ goodT (typ a) (typ b) (typ c) := by
  have e : ∀ x : F, gval (typ x) = x.val.gcd 45 := by decide +kernel
  unfold fits goodT; rw [e, e, e]

private def perY : Fin 6 → Fin 6 → ℕ :=
  ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 6], ![0, 2, 0, 2, 0, 30], ![0, 0, 0, 0, 0, 0],
    ![0, 10, 30, 10, 0, 30], ![0, 0, 0, 0, 0, 0]]

private def perX : Fin 6 → ℕ :=
  ![0, 24, 120, 0, 600, 0]

private theorem number :
    ((univ : Finset (F × F × F)).filter (fun p ↦ fits p.1 p.2.1 p.2.2)).card = 3936 := by
  have z : ∀ a b : Fin 6, (∑ t : F, if goodT a b (typ t) then 1 else 0) = perY a b := by
    decide +kernel
  have y : ∀ a : Fin 6, (∑ t : F, perY a (typ t)) = perX a := by decide +kernel
  rw [card_filter, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, fitEq, z, y];
  decide +kernel

/-- **The smallest cyclic Freiman models of a three-by-two-by-two box**

Let $B=\{0,1,2\}\times\{0,1\}^2$. For a positive integer $m$, a map into $\mathbb Z/m\mathbb Z$
is a Freiman isomorphism of order two onto its image when $a+b=c+d$ holds exactly when
$f(a)+f(b)=f(c)+f(d)$.
Such a map has the form $f(i,j,k)=t+ix+jy+kz$. Since $|B+B|=45$, one needs $m\ge45$;
$(x,y,z)=(1,5,15)$ works at equality. There are exactly 3936 possibilities for $(x,y,z)$
there, before choosing $t$. Write $g(a)=\gcd(a,45)$. Up to exchanging $y,z$, the possible
values of $(g(x),g(y),g(z))$ are $(1,5,15),(3,1,15),(3,5,15),(9,1,3),(9,1,15),(9,3,5)$
and $(9,5,15)$. Every choice of residues with these gcds gives an isomorphism.

Source: Emmanuel Kowalski, [Introduction to additive combinatorics](https://people.math.ethz.ch/~kowalski/additive-combinatorics.pdf#page=28),
§2.2, Proposition 2.2.2 and Example 2.2.5(2)–(3), pp. 23–25. The minimum modulus and
classification for this box are derived here. -/
public theorem smallest_cyclic_freiman_models_of_a_three_by_two_by_two_box :
    let addB (a b : Fin 3 × Fin 2 × Fin 2) : Fin 5 × Fin 3 × Fin 3 :=
      (⟨a.1.val + b.1.val, by omega⟩, ⟨a.2.1.val + b.2.1.val, by omega⟩,
        ⟨a.2.2.val + b.2.2.val, by omega⟩)
    let iso (m : ℕ) (f : (Fin 3 × Fin 2 × Fin 2) → ZMod m) : Prop :=
      ∀ a b c d, addB a b = addB c d ↔ f a + f b = f c + f d
    let form (m : ℕ) (t x y z : ZMod m) (a : Fin 3 × Fin 2 × Fin 2) : ZMod m :=
      t + a.1.val * x + a.2.1.val * y + a.2.2.val * z
    let forms : Finset (ℕ × ℕ × ℕ) :=
      {(1, 5, 15), (3, 1, 15), (3, 5, 15), (9, 1, 3), (9, 1, 15), (9, 3, 5), (9, 5, 15)}
    let fits (x y z : ZMod 45) : Prop :=
      let i := x.val.gcd 45;
      let j := y.val.gcd 45;
      let k := z.val.gcd 45;
      (i, j, k) ∈ forms ∨ (i, k, j) ∈ forms
    (∀ m : ℕ,
        ∀ f : (Fin 3 × Fin 2 × Fin 2) → ZMod (m + 1),
          iso (m + 1) f → 45 ≤ m + 1 ∧ ∃ t x y z : ZMod (m + 1), f = form (m + 1) t x y z) ∧
      iso 45 (form 45 0 1 5 15) ∧
        (∀ t x y z : ZMod 45, iso 45 (form 45 t x y z) ↔ fits x y z) ∧
          Nat.card { p : ZMod 45 × ZMod 45 × ZMod 45 // iso 45 (form 45 0 p.1 p.2.1 p.2.2) } =
            3936 := by
  intro addB iso form forms fits
  have ce :
    ∀ t x y z : F,
      MetaMathlibExt.iso 45 (MetaMathlibExt.form 45 t x y z) ↔ MetaMathlibExt.fits x y z :=
    fun t x y z ↦ (equivI t x y z).trans (cls _ _ _)
  refine ⟨?_, (ce 0 1 5 15).mpr (by decide), ce, ?_⟩
  · intro m f h; have af := affine f h; refine ⟨?_, af⟩; obtain ⟨t, x, y, z, eq⟩ := af;
    rw [eq] at h; have b := Fintype.card_le_of_injective _ ((equivI t x y z).mp h);
    simpa [Q, ZMod.card] using b
  · let e :
      { p : F × F × F // MetaMathlibExt.iso 45 (MetaMathlibExt.form 45 0 p.1 p.2.1 p.2.2) } ≃
        { p : F × F × F // MetaMathlibExt.fits p.1 p.2.1 p.2.2 } :=
      Equiv.subtypeEquivRight (fun p ↦ ce 0 p.1 p.2.1 p.2.2);
    change
      Nat.card
          { p : F × F × F //
            MetaMathlibExt.iso 45 (MetaMathlibExt.form 45 0 p.1 p.2.1 p.2.2) } =
        _;
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]; exact number

end MetaMathlibExt
