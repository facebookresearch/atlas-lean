/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Unit Plücker chart counts for a split genus-three flag
-/
namespace SiegelFlagCharts
open Matrix Finset
variable {R : Type*}
private abbrev J :=
  Fin 3

private abbrev C :=
  J → Bool

private abbrev V (R : Type*) :=
  J → R

private abbrev A (R : Type*) :=
  Matrix J J R

private abbrev S (R : Type*) :=
  Fin 6 → R

private def sym (a : S R) : A R :=
  !![a 0, a 1, a 2; a 1, a 3, a 4; a 2, a 4, a 5]

private def read (a : A R) : S R :=
  ![a 0 0, a 0 1, a 0 2, a 1 1, a 1 2, a 2 2]

private lemma readS (a : S R) : read (sym a) = a := by funext i; fin_cases i <;> rfl

private lemma symS (a : S R) : (sym a)ᵀ = sym a := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma symRead (a : A R) (h : aᵀ = a) : sym (read a) = a := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact congrFun (congrFun h _) _

private def low (c : C) (x y : V R) : V R := fun i => if c i then y i else x i

private def high [Neg R] (c : C) (x y : V R) : V R := fun i => if c i then -x i else y i

private def pair [Neg R] (c : C) (x y : V R) : V R × V R :=
  (fun i => if c i then -y i else x i, fun i => if c i then x i else y i)

private lemma coordinates [AddCommGroup R] (c : C) (x y : V R) :
    low c (pair c x y).1 (pair c x y).2 = x ∧ high c (pair c x y).1 (pair c x y).2 = y :=
  by constructor <;> funext i <;> cases h : c i <;> simp [low, high, pair, h]

private lemma inverseC [AddCommGroup R] (c : C) (x y : V R) :
    pair c (low c x y) (high c x y) = (x, y) := by
  apply Prod.ext <;> funext i <;> cases h : c i <;> simp [low, high, pair, h]

private def graph [CommRing R] (c : C) (a : S R) : Set (V R × V R) :=
  {z | high c z.1 z.2 = sym a *ᵥ low c z.1 z.2}

private def proj [CommRing R] (d : C) (L : Set (V R × V R)) : L → V R := fun z =>
  low d z.val.1 z.val.2

private def basisPt [CommRing R] (c : C) (a : S R) (x : V R) : ↥(graph c a) :=
  ⟨pair c x (sym a *ᵥ x), by
    change high c _ _ = sym a *ᵥ low c _ _
    rw [(coordinates ..).1, (coordinates ..).2]⟩

private def parametrization [CommRing R] (c : C) (a : S R) : V R ≃ ↥(graph c a)
    where
  toFun := basisPt c a
  invFun := proj c _
  left_inv x := (coordinates ..).1
  right_inv
    z := by
    apply Subtype.ext
    change pair c (low c z.val.1 z.val.2) (sym a *ᵥ low c z.val.1 z.val.2) = z.val
    rw [← z.property, inverseC]

private lemma graphInj [CommRing R] (c : C) : Function.Injective (graph (R := R) c) := by
  intro a b e
  have eq (x : V R) : sym a *ᵥ x = sym b *ᵥ x := by
    have h := (basisPt c a x).property
    change pair c x (sym a *ᵥ x) ∈ graph c a at h; rw [e] at h
    change high c _ _ = sym b *ᵥ low c _ _ at h
    rwa [(coordinates ..).1, (coordinates ..).2] at h
  have h : sym a = sym b := Matrix.mulVec_injective (funext eq)
  exact (readS a).symm.trans ((congrArg read h).trans (readS b))

private noncomputable def chart {R : Type*} [CommRing R] [Fintype R] (c : C) :
    Finset (Set (V R × V R)) := by classical exact univ.image (graph c)

private noncomputable def atlas (R : Type*) [CommRing R] [Fintype R] :
    Finset (Set (V R × V R)) := by classical exact univ.biUnion chart

private def mask (c d : C) : C := fun i => xor (c i) (d i)

private def select [CommRing R] (m : C) (a : S R) : A R := fun i j =>
  if m i then sym a i j else (1 : A R) i j

private def changeM [CommRing R] (c d : C) (a : S R) : A R := fun i j =>
  if d i then (if c i then (1 : A R) i j else sym a i j)
  else if c i then -(sym a i j) else (1 : A R) i j

private def residual [CommRing R] (c d : C) (a : S R) : A R := fun i j =>
  if d i then (if c i then sym a i j else -(1 : A R) i j)
  else if c i then (1 : A R) i j else sym a i j

private lemma action [CommRing R] (c d : C) (a : S R) (x : V R) :
    let z := (basisPt c a x).val
    low d z.1 z.2 = changeM c d a *ᵥ x ∧ high d z.1 z.2 = residual c d a *ᵥ x := by
  dsimp only
  constructor <;> funext i <;> cases h : c i <;> cases k : d i <;>
    simp [low, high, basisPt, pair, changeM, residual, h, k, Matrix.mulVec, dotProduct,
      Matrix.one_apply, ite_mul, Finset.sum_neg_distrib]

private lemma pairing [CommRing R] (c d : C) (a : S R) :
    (changeM c d a)ᵀ * residual c d a = (residual c d a)ᵀ * changeM c d a := by
  let X := changeM c d a; let Y := residual c d a; apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have e (k : J) :
    X k i * Y k j - Y k i * X k j =
      (1 : A R) k i * sym a k j - sym a k i * (1 : A R) k j :=
    by cases h : c k <;> cases g : d k <;> simp [X, Y, changeM, residual, h, g] <;> ring
  change (∑ k : J, (X k i * Y k j - Y k i * X k j)) = 0
  rw [sum_congr rfl (fun k _ => e k), Finset.sum_sub_distrib]
  change ((1 : A R)ᵀ * sym a) i j - ((sym a)ᵀ * (1 : A R)) i j = 0
  rw [transpose_one, one_mul, symS, mul_one, sub_self]

private lemma testM [CommRing R] (c d : C) (a : S R) :
    IsUnit (changeM c d a) ↔ IsUnit ((select (mask c d) a).det) := by
  let sign : A R := diagonal (fun i => if c i ∧ !d i then -1 else 1)
  have eq : changeM c d a = sign * select (mask c d) a := by
    apply Matrix.ext; intro i j
    rw [diagonal_mul]
    cases h : c i <;> cases k : d i <;> simp [mask, changeM, select, h, k]
  have es : sign * sign = 1 := by
    rw [show
        sign * sign =
          diagonal
            (fun i =>
              (if c i ∧ !d i then (-1 : R) else 1) * (if c i ∧ !d i then (-1 : R) else 1))
        from Matrix.diagonal_mul_diagonal _ _,
      ← diagonal_one]
    congr; funext i; split_ifs <;> simp
  have u : IsUnit sign := ⟨⟨_, _, es, es⟩, rfl⟩; rw [eq, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro h; have hh := u.mul h; simpa only [← Matrix.mul_assoc, es, one_mul] using hh
  · exact u.mul

private lemma chartIff [CommRing R] [Fintype R] (c d : C) (a : S R) :
    graph c a ∈ chart d ↔ IsUnit (changeM c d a) := by
  classical constructor
  · intro h; obtain ⟨b, _, e⟩ := mem_image.mp h
    apply Matrix.mulVec_surjective_iff_isUnit.mp; intro u; let z := basisPt d b u
    have hz : z.val ∈ graph c a := Set.ext_iff.mp e z.val |>.mp z.property
    obtain ⟨x, hx⟩ := (parametrization c a).surjective ⟨z.val, hz⟩; refine ⟨x, ?_⟩
    have h := congrArg (fun v : ↥(graph c a) => low d v.val.1 v.val.2) hx
    exact (action c d a x).1.symm.trans (h.trans (coordinates ..).1)
  · rintro ⟨u, eu⟩; let X := changeM c d a; let Y := residual c d a
    let b : A R := Y * ↑u⁻¹
    have e : b * X = Y := by
      change Y * ↑u⁻¹ * changeM c d a = Y
      rw [← eu, Matrix.mul_assoc]; simp
    have sb : bᵀ = b := by
      have z := pairing c d a; change Xᵀ * Y = Yᵀ * X at z
      rw [← e, transpose_mul, ← Matrix.mul_assoc] at z
      have hX : IsUnit X := ⟨u, eu⟩; have ht : IsUnit Xᵀ := (isUnit_transpose X).mpr hX
      exact (ht.mul_right_inj.mp (hX.mul_left_inj.mp z)).symm
    refine mem_image.mpr ⟨read b, mem_univ _, ?_⟩; ext z; constructor
    · intro hz; let t := low d z.1 z.2; let x : V R := (↑u⁻¹ : A R) *ᵥ t
      have xm : X *ᵥ x = t := by
        change changeM c d a *ᵥ (↑u⁻¹ *ᵥ t) = t
        rw [← eu, Matrix.mulVec_mulVec]; simp
      let w := basisPt c a x; have h := action c d a x
      have L : low d w.val.1 w.val.2 = low d z.1 z.2 := h.1.trans xm
      have H : high d w.val.1 w.val.2 = high d z.1 z.2 := by
        change high d z.1 z.2 = sym (read b) *ᵥ t at hz; rw [symRead b sb] at hz
        rw [h.2]; change Y *ᵥ x = high d z.1 z.2; rw [← e, ← Matrix.mulVec_mulVec, xm, hz]
      have eq : w.val = z :=
        (inverseC d w.val.1 w.val.2).symm.trans
          ((congrArg₂ (pair d) L H).trans (inverseC d z.1 z.2))
      exact eq ▸ w.property
    · intro hz; obtain ⟨x, hx⟩ := (parametrization c a).surjective ⟨z, hz⟩
      have e' : (basisPt c a x).val = z := congrArg Subtype.val hx; rw [← e']
      change high d _ _ = sym (read b) *ᵥ low d _ _
      rw [(action c d a x).1, (action c d a x).2, symRead b sb, Matrix.mulVec_mulVec]
      change Y *ᵥ x = (b * X) *ᵥ x; rw [e]

private noncomputable def score [CommRing R] (a : S R) : ℕ := by
  classical exact (univ.filter (fun d : C => IsUnit ((select d a).det))).card

private noncomputable def how [CommRing R] [Fintype R] (L : Set (V R × V R)) : ℕ := by
  classical exact (univ.filter (fun d : C => L ∈ chart d)).card

private lemma xorInv (c d : C) : mask c (mask c d) = d := by
  funext i
  cases h : c i <;> cases g : d i <;> simp [mask, h, g]

private lemma formulas [CommRing R] [Fintype R] (c : C) (a : S R) :
    how (graph c a) = score a := by
  classical
  let U := univ.filter (fun d : C => graph c a ∈ chart d)
  let W := univ.filter (fun d : C => IsUnit ((select d a).det))
  have e : U.image (mask c) = W := by
    ext j; simp only [U, W, mem_image, mem_filter, mem_univ, true_and, chartIff, testM]
    constructor
    · rintro ⟨j, h, rfl⟩; exact h
    · intro h; exact ⟨mask c j, by rw [xorInv]; exact h, xorInv ..⟩
  have inj : Function.Injective (mask c) := Function.LeftInverse.injective (xorInv c)
  have hu : how (graph c a) = U.card := by
    unfold how; apply congrArg Finset.card; ext x
    simp [U]
  have hw : score a = W.card := by
    unfold score; apply congrArg Finset.card; ext x
    simp [W]
  rw [hu, hw, ← e, card_image_of_injective _ inj]

private noncomputable def stratum [CommRing R] [Fintype R] (k : ℕ) :
    Finset (Set (V R × V R)) := by classical exact (atlas R).filter fun L => how L = k

private lemma doubleCount [CommRing R] [Fintype R] (k : ℕ) :
    k * (stratum (R := R) k).card = 8 * (univ.filter (fun a : S R => score a = k)).card := by
  classical let H := stratum (R := R) k
  have first (c : C) :
    H.filter (fun z => z ∈ chart c) =
      (univ.filter (fun a : S R => score a = k)).image (graph c) := by
    ext z; simp only [H, stratum, mem_filter, mem_image, mem_univ, true_and]; constructor
    · rintro ⟨⟨_, h⟩, t⟩; obtain ⟨a, _, rfl⟩ := mem_image.mp t
      exact ⟨a, (formulas c a).symm.trans h, rfl⟩
    · rintro ⟨a, h, rfl⟩
      have hit : graph c a ∈ chart c := mem_image_of_mem _ (mem_univ _)
      exact ⟨⟨mem_biUnion.mpr ⟨c, mem_univ _, hit⟩, (formulas c a).trans h⟩, hit⟩
  have lower (L : Set (V R × V R)) (h : L ∈ H) :
    ∑ c : C, (if L ∈ chart c then 1 else 0 : ℕ) = k := by
    rw [sum_boole]
    exact (mem_filter.mp h).2
  calc
    _ = ∑ L ∈ H, ∑ c : C, (if L ∈ chart c then 1 else 0 : ℕ) := by
      rw [sum_congr rfl (fun L h => lower L h), sum_const, nsmul_eq_mul, mul_comm]; rfl
    _ = ∑ c : C, (H.filter (fun z => z ∈ chart c)).card := by
      rw [sum_comm]
      simp only [sum_boole, Nat.cast_id]
    _ = _ := by
      simp only [first, card_image_of_injective _ (graphInj _), sum_const, card_univ,
        nsmul_eq_mul]
      rfl

private lemma noEmpty [CommRing R] [Fintype R] : (stratum (R := R) 0) = ∅ := by
  classical apply eq_empty_iff_forall_notMem.mpr; intro L h
  obtain ⟨ha, eq⟩ := mem_filter.mp h; obtain ⟨c, _, hc⟩ := mem_biUnion.mp ha
  exact (card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩).ne' eq

private abbrev P :=
  Fin 2

private def p (b : P) : ℕ :=
  (![1, 2] : P → ℕ) b + 1

private abbrev K (b : P) :=
  ZMod (p b)

private instance instFlagPrime (b : P) : Fact (p b).Prime :=
  ⟨by fin_cases b <;> decide⟩

private abbrev prior (b : P) : ℕ :=
  (if b = 0 then 3 else 8) + 1

private abbrev W (b : P) :=
  ZMod (prior b)

private lemma power (b : P) : prior b = (p b) ^ 2 := by fin_cases b <;> rfl

private def red (b : P) : W b →+* K b :=
  ZMod.castHom (show p b ∣ prior b by rw [power, pow_two]; exact dvd_mul_right ..) _

private def mapS {R T : Type*} (f : R → T) (a : S R) : S T :=
  f ∘ a

private def mapPoint {R T : Type*} (f : R → T) (v : V R × V R) : V T × V T :=
  (f ∘ v.1, f ∘ v.2)

private def digit (b : P) (a : W b) : K b :=
  (a.val / p b : ℕ)

private def join (b : P) (x y : K b) : W b :=
  (x.val + p b * y.val : ℕ)

private lemma expand (b : P) :
    (∀ x y : K b, red b (join b x y) = x ∧ digit b (join b x y) = y) ∧
      (∀ u : W b, join b (red b u) (digit b u) = u) ∧
        ∀ u : W b, IsUnit u ↔ IsUnit (red b u) :=
  by fin_cases b <;> decide +kernel

private lemma mapSym {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (a : S R) :
    (sym a).map f = sym (mapS f a) := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma mapSelect {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (m : C)
    (a : S R) : (select m a).map f = select m (mapS f a) := by
  apply Matrix.ext
  intro i j
  by_cases h : m i <;> simp only [select, map_apply, h, ↓reduceIte] <;>
    first
    | exact congrFun (congrFun (mapSym f a) i) j
    | (simp [Matrix.one_apply])

private lemma descent (b : P) (a : S (W b)) (m : C) :
    IsUnit ((select m a).det) ↔ IsUnit ((select m (mapS (red b) a)).det) := by
  rw [(expand b).2.2,
    show red b (select m a).det = ((select m a).map (red b)).det from RingHom.map_det ..,
    mapSelect]

private lemma scoreRed (b : P) (a : S (W b)) : score a = score (mapS (red b) a) := by
  classical unfold score; congr 1; ext m
  simp only [mem_filter, mem_univ, true_and, descent]

private def chartScore (b : P) (a : S (K b)) : ℕ :=
  let x := a 0
  let y := a 1
  let z := a 2
  let u := a 3
  let v := a 4
  let w := a 5
  1 +
    ([x, u, w, x * u - y ^ 2, x * w - z ^ 2, u * w - v ^ 2,
            x * (u * w - v ^ 2) - y * (y * w - z * v) + z * (y * v - u * z)] :
          List (K b)).countP
      (· ≠ 0)

private def minor3 [CommRing R] (m : C) (a : S R) : R :=
  if m 0 then
    (if m 1 then
      (if m 2 then
        a 0 * (a 3 * a 5 - a 4 ^ 2) - a 1 * (a 1 * a 5 - a 2 * a 4) +
          a 2 * (a 1 * a 4 - a 3 * a 2)
      else a 0 * a 3 - a 1 ^ 2)
    else if m 2 then a 0 * a 5 - a 2 ^ 2 else a 0)
  else if m 1 then (if m 2 then a 3 * a 5 - a 4 ^ 2 else a 3) else if m 2 then a 5 else 1

private lemma minorEq [CommRing R] (m : C) (a : S R) : (select m a).det = minor3 m a := by
  rw [Matrix.det_fin_three]
  cases h : m 0 <;> cases j : m 1 <;> cases l : m 2 <;>
      simp [select, sym, minor3, h, j, l] <;>
    ring

private def finiteScore (b : P) (a : S (K b)) : ℕ :=
  (univ.filter (fun d : C => minor3 d a ≠ 0)).card

private lemma agree0 : ∀ a : S (K 0), finiteScore 0 a = chartScore 0 a := by
  decide +kernel

private lemma agree1 : ∀ a : S (K 1), finiteScore 1 a = chartScore 1 a := by
  decide +kernel

private lemma fastScore (b : P) (a : S (K b)) : score a = chartScore b a := by
  have eq : score a = finiteScore b a := by
    unfold score finiteScore
    apply congrArg Finset.card; ext d
    simp only [mem_filter, mem_univ, true_and, minorEq, isUnit_iff_ne_zero]
  rw [eq]; fin_cases b
  · exact agree0 a
  · exact agree1 a

private def histogram (b : P) (k : ℕ) : ℕ :=
  ((if b = 0 then #[0, 8, 24, 32, 22, 24, 24, 0, 1]
      else #[0, 8, 48, 128, 136, 256, 320, 192, 32]).getD
    k 0)

private lemma bins (b : P) (k : Fin 9) :
    8 * (univ.filter (fun a : S (K b) => chartScore b a = k.val)).card =
      k.val * histogram b k.val :=
  by fin_cases b <;> fin_cases k <;> decide +kernel

private lemma lowCount (b : P) (k : Fin 9) :
    (stratum (R := K b) k.val).card = histogram b k.val := by
  by_cases hk : k.val = 0
  · rw [hk, noEmpty, card_empty]; fin_cases b <;> rfl
  · have z := doubleCount (R := K b) k.val
    have f :
      (univ.filter (fun a : S (K b) => score a = k.val)) =
        univ.filter (fun a : S (K b) => chartScore b a = k.val) :=
      by ext a; simp [fastScore]
    rw [f, bins] at z; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) z

private noncomputable def liftFlag (b : P) (L : Set (V (W b) × V (W b))) :
    Set (V (K b) × V (K b)) :=
  mapPoint (red b) '' L

private lemma flagReduction (b : P) (c : C) (a : S (W b)) :
    liftFlag b (graph c a) = graph c (mapS (red b) a) := by
  let f := red b
  have ev (u : V (W b)) :
    mapPoint f (basisPt c a u).val = (basisPt c (mapS f a) (f ∘ u)).val := by
    have h : f ∘ ((sym a) *ᵥ u) = sym (mapS f a) *ᵥ (f ∘ u) := by
      rw [← mapSym]; funext j
      simp [Matrix.mulVec, dotProduct]
    change
      mapPoint f (pair c u (sym a *ᵥ u)) = pair c (f ∘ u) (sym (mapS f a) *ᵥ (f ∘ u))
    rw [← h]; apply Prod.ext <;> funext i <;> cases e : c i <;> simp [mapPoint, pair, e]
  ext z; constructor
  · rintro ⟨x, hx, rfl⟩; obtain ⟨u, eq⟩ := (parametrization c a).surjective ⟨x, hx⟩
    rw [← show (basisPt c a u).val = x from congrArg Subtype.val eq, ev]
    exact (basisPt ..).property
  · intro h; obtain ⟨u, eq⟩ := (parametrization c (mapS f a)).surjective ⟨z, h⟩
    let y : V (W b) := fun k => join b (u k) 0
    have fy : f ∘ y = u := by funext k; exact ((expand b).1 _ _).1
    exact
      ⟨_, (basisPt c a y).property,
        (ev y).trans
          ((congrArg (fun v => (basisPt c (mapS f a) v).val) fy).trans
            (congrArg Subtype.val eq))⟩

private lemma lifts (b : P) {L : Set (V (K b) × V (K b))} (h : L ∈ atlas (K b)) :
    Nat.card { Q : ↥(atlas (W b)) // liftFlag b Q.val = L } = (p b) ^ 6 := by
  classical obtain ⟨c, _, hc⟩ := mem_biUnion.mp h; obtain ⟨a, _, rfl⟩ := mem_image.mp hc
  let up (f : S (K b)) : S (W b) := fun j => join b (a j) (f j)
  have hup (f : S (K b)) : mapS (red b) (up f) = a := by
    funext j
    exact ((expand b).1 _ _).1
  let send (f : S (K b)) : { Q : ↥(atlas (W b)) // liftFlag b Q.val = graph c a } :=
    ⟨⟨graph c (up f), mem_biUnion.mpr ⟨c, mem_univ _, mem_image_of_mem _ (mem_univ _)⟩⟩,
      by rw [flagReduction, hup]⟩
  have hf : Function.Bijective send := by
    constructor
    · intro u v e
      have eq := graphInj c (congrArg (fun q => (q.val.val : Set (V (W b) × V (W b)))) e)
      funext j
      exact
        ((expand b).1 _ _).2.symm.trans
          ((congrArg (digit b) (congrFun eq j)).trans ((expand b).1 _ _).2)
    · rintro ⟨⟨Q, hQ⟩, eq⟩; obtain ⟨d, _, hd⟩ := mem_biUnion.mp hQ
      obtain ⟨T, _, rfl⟩ := mem_image.mp hd
      change liftFlag b (graph d T) = graph c a at eq; rw [flagReduction] at eq
      have h0 : graph d (mapS (red b) T) ∈ chart c := eq ▸ mem_image_of_mem _ (mem_univ a)
      have h1 : graph d T ∈ chart c := by
        rw [chartIff, testM, descent, ← testM, ← chartIff]; exact h0
      obtain ⟨U, _, he⟩ := mem_image.mp h1
      have hr : mapS (red b) U = a :=
        graphInj c
          ((flagReduction b c U).symm.trans
            ((congrArg (liftFlag b) he).trans ((flagReduction b d T).trans eq)))
      refine ⟨fun j => digit b (U j), Subtype.ext (Subtype.ext ?_)⟩
      change graph c (up _) = graph d T; rw [← he]; congr 1; funext j
      change join b (a j) (digit b (U j)) = U j; rw [← congrFun hr j]
      exact (expand b).2.1 _
  rw [← Nat.card_congr (Equiv.ofBijective send hf), Nat.card_fun,
    Nat.card_eq_fintype_card (α := K b), ZMod.card, Nat.card_fin]

private def stacked (X Y : A R) (i : Fin 6) : V R :=
  if i.val < 3 then X (Fin.ofNat 3 i.val) else Y (Fin.ofNat 3 (i.val - 3))

private def project (c : C) (X Y : A R) : A R := fun i => if c i then Y i else X i

private def other [Neg R] (c : C) (X Y : A R) : A R := fun i => if c i then -X i else Y i

private def trip : Fin 20 → J → Fin 6 :=
  ![![0, 1, 2], ![0, 1, 3], ![0, 1, 4], ![0, 1, 5], ![0, 2, 3], ![0, 2, 4], ![0, 2, 5],
    ![0, 3, 4], ![0, 3, 5], ![0, 4, 5], ![1, 2, 3], ![1, 2, 4], ![1, 2, 5], ![1, 3, 4],
    ![1, 3, 5], ![1, 4, 5], ![2, 3, 4], ![2, 3, 5], ![2, 4, 5], ![3, 4, 5]]

private def subframe (k : Fin 20) (X Y : A R) : A R := fun j => stacked X Y (trip k j)

private def volume [CommRing R] (u v w : V R) : R :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

private lemma detRows [CommRing R] (X : A R) : X.det = volume (X 0) (X 1) (X 2) := by
  rw [det_fin_three, volume]; ring

private lemma plucker [CommRing R] (a b c d t : V R) :
    volume a b t * volume c d t =
      volume a c t * volume b d t - volume a d t * volume b c t :=
  by unfold volume; ring

private lemma contracted [CommRing R] (X Y : A R) (s : Xᵀ * Y = Yᵀ * X) (v : V R) :
    volume (X 0) (Y 0) v + volume (X 1) (Y 1) v + volume (X 2) (Y 2) v = 0 := by
  have h (i j : J) : ((Xᵀ * Y) i j - (Yᵀ * X) i j) = 0 := by rw [s, sub_self]
  have h1 := h 1 2; have h2 := h 2 0; have h3 := h 0 1
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three] at h1 h2 h3
  unfold volume; linear_combination v 0 * h1 + v 1 * h2 + v 2 * h3

private lemma coverage {K : Type*} [Field K] (X Y : A K) (s : Xᵀ * Y = Yᵀ * X)
    (z : ∀ c : C, (project c X Y).det = 0) : ∀ k : Fin 20, (subframe k X Y).det = 0 := by
  let u := stacked X Y
  have e0 : volume (u 0) (u 1) (u 2) = 0 := by
    have h := z (![false, false, false])
    rw [detRows] at h; exact h
  have e4 : volume (u 0) (u 1) (u 5) = 0 := by
    have h := z (![false, false, true])
    rw [detRows] at h; exact h
  have e2 : volume (u 0) (u 4) (u 2) = 0 := by
    have h := z (![false, true, false])
    rw [detRows] at h; exact h
  have e6 : volume (u 0) (u 4) (u 5) = 0 := by
    have h := z (![false, true, true])
    rw [detRows] at h; exact h
  have e1 : volume (u 3) (u 1) (u 2) = 0 := by
    have h := z (![true, false, false])
    rw [detRows] at h; exact h
  have e5 : volume (u 3) (u 1) (u 5) = 0 := by
    have h := z (![true, false, true])
    rw [detRows] at h; exact h
  have e3 : volume (u 3) (u 4) (u 2) = 0 := by
    have h := z (![true, true, false])
    rw [detRows] at h; exact h
  have e7 : volume (u 3) (u 4) (u 5) = 0 := by
    have h := z (![true, true, true])
    rw [detRows] at h; exact h
  intro k; fin_cases k
  · rw [detRows]; change volume (u 0) (u 1) (u 2) = 0; have h := e0; unfold volume at *
    linear_combination (1) * h
  · rw [detRows]; change volume (u 0) (u 1) (u 3) = 0
    have iso := contracted X Y s (u 1)
    change
      volume (u 0) (u 3) (u 1) + volume (u 1) (u 4) (u 1) + volume (u 2) (u 5) (u 1) =
        0 at iso
    have sum : volume (u 0) (u 3) (u 1) + volume (u 2) (u 5) (u 1) = 0 := by
      unfold volume at iso ⊢; linear_combination iso
    have h := plucker (u 0) (u 3) (u 2) (u 5) (u 1)
    have q0 : volume (u 0) (u 2) (u 1) = 0 := by
      have h := e0; unfold volume at h ⊢
      linear_combination (-1) * h
    have q1 : volume (u 3) (u 5) (u 1) = 0 := by
      have h := e5; unfold volume at h ⊢
      linear_combination (-1) * h
    have q2 : volume (u 0) (u 5) (u 1) = 0 := by
      have h := e4; unfold volume at h ⊢
      linear_combination (-1) * h
    have q3 : volume (u 3) (u 2) (u 1) = 0 := by
      have h := e1; unfold volume at h ⊢
      linear_combination (-1) * h
    rw [q0, q1, q2, q3, mul_zero, sub_self, mul_eq_zero] at h
    have van : volume (u 0) (u 3) (u 1) = 0 :=
      h.elim id (fun e => by rw [e, add_zero] at sum; exact sum)
    unfold volume at van ⊢; linear_combination (-1) * van
  · rw [detRows]; change volume (u 0) (u 1) (u 4) = 0
    have iso := contracted X Y s (u 0)
    change
      volume (u 0) (u 3) (u 0) + volume (u 1) (u 4) (u 0) + volume (u 2) (u 5) (u 0) =
        0 at iso
    have sum : volume (u 1) (u 4) (u 0) + volume (u 2) (u 5) (u 0) = 0 := by
      unfold volume at iso ⊢; linear_combination iso
    have h := plucker (u 1) (u 4) (u 2) (u 5) (u 0)
    have q0 : volume (u 1) (u 2) (u 0) = 0 := by
      have h := e0; unfold volume at h ⊢
      linear_combination (1) * h
    have q1 : volume (u 4) (u 5) (u 0) = 0 := by
      have h := e6; unfold volume at h ⊢
      linear_combination (1) * h
    have q2 : volume (u 1) (u 5) (u 0) = 0 := by
      have h := e4; unfold volume at h ⊢
      linear_combination (1) * h
    have q3 : volume (u 4) (u 2) (u 0) = 0 := by
      have h := e2; unfold volume at h ⊢
      linear_combination (1) * h
    rw [q0, q1, q2, q3, mul_zero, sub_self, mul_eq_zero] at h
    have van : volume (u 1) (u 4) (u 0) = 0 :=
      h.elim id (fun e => by rw [e, add_zero] at sum; exact sum)
    unfold volume at van ⊢; linear_combination (1) * van
  · rw [detRows]; change volume (u 0) (u 1) (u 5) = 0; have h := e4; unfold volume at *
    linear_combination (1) * h
  · rw [detRows]; change volume (u 0) (u 2) (u 3) = 0
    have iso := contracted X Y s (u 2)
    change
      volume (u 0) (u 3) (u 2) + volume (u 1) (u 4) (u 2) + volume (u 2) (u 5) (u 2) =
        0 at iso
    have sum : volume (u 0) (u 3) (u 2) + volume (u 1) (u 4) (u 2) = 0 := by
      unfold volume at iso ⊢; linear_combination iso
    have h := plucker (u 0) (u 3) (u 1) (u 4) (u 2)
    have q0 : volume (u 0) (u 1) (u 2) = 0 := by
      have h := e0; unfold volume at h ⊢
      linear_combination (1) * h
    have q1 : volume (u 3) (u 4) (u 2) = 0 := by
      have h := e3; unfold volume at h ⊢
      linear_combination (1) * h
    have q2 : volume (u 0) (u 4) (u 2) = 0 := by
      have h := e2; unfold volume at h ⊢
      linear_combination (1) * h
    have q3 : volume (u 3) (u 1) (u 2) = 0 := by
      have h := e1; unfold volume at h ⊢
      linear_combination (1) * h
    rw [q0, q1, q2, q3, mul_zero, sub_self, mul_eq_zero] at h
    have van : volume (u 0) (u 3) (u 2) = 0 :=
      h.elim id (fun e => by rw [e, add_zero] at sum; exact sum)
    unfold volume at van ⊢; linear_combination (-1) * van
  · rw [detRows]; change volume (u 0) (u 2) (u 4) = 0; have h := e2; unfold volume at *
    linear_combination (-1) * h
  · rw [detRows]; change volume (u 0) (u 2) (u 5) = 0
    have iso := contracted X Y s (u 0)
    change
      volume (u 0) (u 3) (u 0) + volume (u 1) (u 4) (u 0) + volume (u 2) (u 5) (u 0) =
        0 at iso
    have sum : volume (u 2) (u 5) (u 0) + volume (u 1) (u 4) (u 0) = 0 := by
      unfold volume at iso ⊢; linear_combination iso
    have h := plucker (u 2) (u 5) (u 1) (u 4) (u 0)
    have q0 : volume (u 2) (u 1) (u 0) = 0 := by
      have h := e0; unfold volume at h ⊢
      linear_combination (-1) * h
    have q1 : volume (u 5) (u 4) (u 0) = 0 := by
      have h := e6; unfold volume at h ⊢
      linear_combination (-1) * h
    have q2 : volume (u 2) (u 4) (u 0) = 0 := by
      have h := e2; unfold volume at h ⊢
      linear_combination (-1) * h
    have q3 : volume (u 5) (u 1) (u 0) = 0 := by
      have h := e4; unfold volume at h ⊢
      linear_combination (-1) * h
    rw [q0, q1, q2, q3, mul_zero, sub_self, mul_eq_zero] at h
    have van : volume (u 2) (u 5) (u 0) = 0 :=
      h.elim id (fun e => by rw [e, add_zero] at sum; exact sum)
    unfold volume at van ⊢; linear_combination (1) * van
  · rw [detRows]; change volume (u 0) (u 3) (u 4) = 0
    have iso := contracted X Y s (u 4)
    change
      volume (u 0) (u 3) (u 4) + volume (u 1) (u 4) (u 4) + volume (u 2) (u 5) (u 4) =
        0 at iso
    have sum : volume (u 0) (u 3) (u 4) + volume (u 2) (u 5) (u 4) = 0 := by
      unfold volume at iso ⊢; linear_combination iso
    have h := plucker (u 0) (u 3) (u 2) (u 5) (u 4)
    have q0 : volume (u 0) (u 2) (u 4) = 0 := by
      have h := e2; unfold volume at h ⊢
      linear_combination (-1) * h
    have q1 : volume (u 3) (u 5) (u 4) = 0 := by
      have h := e7; unfold volume at h ⊢
      linear_combination (-1) * h
    have q2 : volume (u 0) (u 5) (u 4) = 0 := by
      have h := e6; unfold volume at h ⊢
      linear_combination (-1) * h
    have q3 : volume (u 3) (u 2) (u 4) = 0 := by
      have h := e3; unfold volume at h ⊢
      linear_combination (-1) * h
    rw [q0, q1, q2, q3, mul_zero, sub_self, mul_eq_zero] at h
    have van : volume (u 0) (u 3) (u 4) = 0 :=
      h.elim id (fun e => by rw [e, add_zero] at sum; exact sum)
    unfold volume at van ⊢; linear_combination (1) * van
  · rw [detRows]; change volume (u 0) (u 3) (u 5) = 0
    have iso := contracted X Y s (u 5)
    change
      volume (u 0) (u 3) (u 5) + volume (u 1) (u 4) (u 5) + volume (u 2) (u 5) (u 5) =
        0 at iso
    have sum : volume (u 0) (u 3) (u 5) + volume (u 1) (u 4) (u 5) = 0 := by
      unfold volume at iso ⊢; linear_combination iso
    have h := plucker (u 0) (u 3) (u 1) (u 4) (u 5)
    have q0 : volume (u 0) (u 1) (u 5) = 0 := by
      have h := e4; unfold volume at h ⊢
      linear_combination (1) * h
    have q1 : volume (u 3) (u 4) (u 5) = 0 := by
      have h := e7; unfold volume at h ⊢
      linear_combination (1) * h
    have q2 : volume (u 0) (u 4) (u 5) = 0 := by
      have h := e6; unfold volume at h ⊢
      linear_combination (1) * h
    have q3 : volume (u 3) (u 1) (u 5) = 0 := by
      have h := e5; unfold volume at h ⊢
      linear_combination (1) * h
    rw [q0, q1, q2, q3, mul_zero, sub_self, mul_eq_zero] at h
    have van : volume (u 0) (u 3) (u 5) = 0 :=
      h.elim id (fun e => by rw [e, add_zero] at sum; exact sum)
    unfold volume at van ⊢; linear_combination (1) * van
  · rw [detRows]; change volume (u 0) (u 4) (u 5) = 0; have h := e6; unfold volume at *
    linear_combination (1) * h
  · rw [detRows]; change volume (u 1) (u 2) (u 3) = 0; have h := e1; unfold volume at *
    linear_combination (1) * h
  · rw [detRows]; change volume (u 1) (u 2) (u 4) = 0
    have iso := contracted X Y s (u 2)
    change
      volume (u 0) (u 3) (u 2) + volume (u 1) (u 4) (u 2) + volume (u 2) (u 5) (u 2) =
        0 at iso
    have sum : volume (u 1) (u 4) (u 2) + volume (u 0) (u 3) (u 2) = 0 := by
      unfold volume at iso ⊢; linear_combination iso
    have h := plucker (u 1) (u 4) (u 0) (u 3) (u 2)
    have q0 : volume (u 1) (u 0) (u 2) = 0 := by
      have h := e0; unfold volume at h ⊢
      linear_combination (-1) * h
    have q1 : volume (u 4) (u 3) (u 2) = 0 := by
      have h := e3; unfold volume at h ⊢
      linear_combination (-1) * h
    have q2 : volume (u 1) (u 3) (u 2) = 0 := by
      have h := e1; unfold volume at h ⊢
      linear_combination (-1) * h
    have q3 : volume (u 4) (u 0) (u 2) = 0 := by
      have h := e2; unfold volume at h ⊢
      linear_combination (-1) * h
    rw [q0, q1, q2, q3, mul_zero, sub_self, mul_eq_zero] at h
    have van : volume (u 1) (u 4) (u 2) = 0 :=
      h.elim id (fun e => by rw [e, add_zero] at sum; exact sum)
    unfold volume at van ⊢; linear_combination (-1) * van
  · rw [detRows]; change volume (u 1) (u 2) (u 5) = 0
    have iso := contracted X Y s (u 1)
    change
      volume (u 0) (u 3) (u 1) + volume (u 1) (u 4) (u 1) + volume (u 2) (u 5) (u 1) =
        0 at iso
    have sum : volume (u 2) (u 5) (u 1) + volume (u 0) (u 3) (u 1) = 0 := by
      unfold volume at iso ⊢; linear_combination iso
    have h := plucker (u 2) (u 5) (u 0) (u 3) (u 1)
    have q0 : volume (u 2) (u 0) (u 1) = 0 := by
      have h := e0; unfold volume at h ⊢
      linear_combination (1) * h
    have q1 : volume (u 5) (u 3) (u 1) = 0 := by
      have h := e5; unfold volume at h ⊢
      linear_combination (1) * h
    have q2 : volume (u 2) (u 3) (u 1) = 0 := by
      have h := e1; unfold volume at h ⊢
      linear_combination (1) * h
    have q3 : volume (u 5) (u 0) (u 1) = 0 := by
      have h := e4; unfold volume at h ⊢
      linear_combination (1) * h
    rw [q0, q1, q2, q3, mul_zero, sub_self, mul_eq_zero] at h
    have van : volume (u 2) (u 5) (u 1) = 0 :=
      h.elim id (fun e => by rw [e, add_zero] at sum; exact sum)
    unfold volume at van ⊢; linear_combination (1) * van
  · rw [detRows]; change volume (u 1) (u 3) (u 4) = 0
    have iso := contracted X Y s (u 3)
    change
      volume (u 0) (u 3) (u 3) + volume (u 1) (u 4) (u 3) + volume (u 2) (u 5) (u 3) =
        0 at iso
    have sum : volume (u 1) (u 4) (u 3) + volume (u 2) (u 5) (u 3) = 0 := by
      unfold volume at iso ⊢; linear_combination iso
    have h := plucker (u 1) (u 4) (u 2) (u 5) (u 3)
    have q0 : volume (u 1) (u 2) (u 3) = 0 := by
      have h := e1; unfold volume at h ⊢
      linear_combination (1) * h
    have q1 : volume (u 4) (u 5) (u 3) = 0 := by
      have h := e7; unfold volume at h ⊢
      linear_combination (1) * h
    have q2 : volume (u 1) (u 5) (u 3) = 0 := by
      have h := e5; unfold volume at h ⊢
      linear_combination (1) * h
    have q3 : volume (u 4) (u 2) (u 3) = 0 := by
      have h := e3; unfold volume at h ⊢
      linear_combination (1) * h
    rw [q0, q1, q2, q3, mul_zero, sub_self, mul_eq_zero] at h
    have van : volume (u 1) (u 4) (u 3) = 0 :=
      h.elim id (fun e => by rw [e, add_zero] at sum; exact sum)
    unfold volume at van ⊢; linear_combination (-1) * van
  · rw [detRows]; change volume (u 1) (u 3) (u 5) = 0; have h := e5; unfold volume at *
    linear_combination (-1) * h
  · rw [detRows]; change volume (u 1) (u 4) (u 5) = 0
    have iso := contracted X Y s (u 5)
    change
      volume (u 0) (u 3) (u 5) + volume (u 1) (u 4) (u 5) + volume (u 2) (u 5) (u 5) =
        0 at iso
    have sum : volume (u 1) (u 4) (u 5) + volume (u 0) (u 3) (u 5) = 0 := by
      unfold volume at iso ⊢; linear_combination iso
    have h := plucker (u 1) (u 4) (u 0) (u 3) (u 5)
    have q0 : volume (u 1) (u 0) (u 5) = 0 := by
      have h := e4; unfold volume at h ⊢
      linear_combination (-1) * h
    have q1 : volume (u 4) (u 3) (u 5) = 0 := by
      have h := e7; unfold volume at h ⊢
      linear_combination (-1) * h
    have q2 : volume (u 1) (u 3) (u 5) = 0 := by
      have h := e5; unfold volume at h ⊢
      linear_combination (-1) * h
    have q3 : volume (u 4) (u 0) (u 5) = 0 := by
      have h := e6; unfold volume at h ⊢
      linear_combination (-1) * h
    rw [q0, q1, q2, q3, mul_zero, sub_self, mul_eq_zero] at h
    have van : volume (u 1) (u 4) (u 5) = 0 :=
      h.elim id (fun e => by rw [e, add_zero] at sum; exact sum)
    unfold volume at van ⊢; linear_combination (1) * van
  · rw [detRows]; change volume (u 2) (u 3) (u 4) = 0; have h := e3; unfold volume at *
    linear_combination (1) * h
  · rw [detRows]; change volume (u 2) (u 3) (u 5) = 0
    have iso := contracted X Y s (u 3)
    change
      volume (u 0) (u 3) (u 3) + volume (u 1) (u 4) (u 3) + volume (u 2) (u 5) (u 3) =
        0 at iso
    have sum : volume (u 2) (u 5) (u 3) + volume (u 1) (u 4) (u 3) = 0 := by
      unfold volume at iso ⊢; linear_combination iso
    have h := plucker (u 2) (u 5) (u 1) (u 4) (u 3)
    have q0 : volume (u 2) (u 1) (u 3) = 0 := by
      have h := e1; unfold volume at h ⊢
      linear_combination (-1) * h
    have q1 : volume (u 5) (u 4) (u 3) = 0 := by
      have h := e7; unfold volume at h ⊢
      linear_combination (-1) * h
    have q2 : volume (u 2) (u 4) (u 3) = 0 := by
      have h := e3; unfold volume at h ⊢
      linear_combination (-1) * h
    have q3 : volume (u 5) (u 1) (u 3) = 0 := by
      have h := e5; unfold volume at h ⊢
      linear_combination (-1) * h
    rw [q0, q1, q2, q3, mul_zero, sub_self, mul_eq_zero] at h
    have van : volume (u 2) (u 5) (u 3) = 0 :=
      h.elim id (fun e => by rw [e, add_zero] at sum; exact sum)
    unfold volume at van ⊢; linear_combination (-1) * van
  · rw [detRows]; change volume (u 2) (u 4) (u 5) = 0
    have iso := contracted X Y s (u 4)
    change
      volume (u 0) (u 3) (u 4) + volume (u 1) (u 4) (u 4) + volume (u 2) (u 5) (u 4) =
        0 at iso
    have sum : volume (u 2) (u 5) (u 4) + volume (u 0) (u 3) (u 4) = 0 := by
      unfold volume at iso ⊢; linear_combination iso
    have h := plucker (u 2) (u 5) (u 0) (u 3) (u 4)
    have q0 : volume (u 2) (u 0) (u 4) = 0 := by
      have h := e2; unfold volume at h ⊢
      linear_combination (1) * h
    have q1 : volume (u 5) (u 3) (u 4) = 0 := by
      have h := e7; unfold volume at h ⊢
      linear_combination (1) * h
    have q2 : volume (u 2) (u 3) (u 4) = 0 := by
      have h := e3; unfold volume at h ⊢
      linear_combination (1) * h
    have q3 : volume (u 5) (u 0) (u 4) = 0 := by
      have h := e6; unfold volume at h ⊢
      linear_combination (1) * h
    rw [q0, q1, q2, q3, mul_zero, sub_self, mul_eq_zero] at h
    have van : volume (u 2) (u 5) (u 4) = 0 :=
      h.elim id (fun e => by rw [e, add_zero] at sum; exact sum)
    unfold volume at van ⊢; linear_combination (-1) * van
  · rw [detRows]; change volume (u 3) (u 4) (u 5) = 0; have h := e7; unfold volume at *
    linear_combination (1) * h

private lemma changeSym [CommRing R] (c : C) (X Y : A R) (h : Xᵀ * Y = Yᵀ * X) :
    let P := project c X Y
    let Q := other c X Y
    Pᵀ * Q = Qᵀ * P := by
  dsimp only; apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sub_eq_zero, ← sum_sub_distrib]
  have e (k : J) :
    ((project c X Y) k i * (other c X Y) k j - (other c X Y) k i * (project c X Y) k j) =
      X k i * Y k j - Y k i * X k j :=
    by cases z : c k <;> simp [project, other, z]; ring
  change
    (∑ k : J,
        ((project c X Y) k i * (other c X Y) k j -
          (other c X Y) k i * (project c X Y) k j)) =
      0
  rw [sum_congr rfl (fun k _ => e k), sum_sub_distrib]
  change (Xᵀ * Y) i j - (Yᵀ * X) i j = 0; rw [h, sub_self]

private def form [CommRing R] (X Y : A R) : Set (V R × V R) :=
  Set.range (fun t : V R => (X *ᵥ t, Y *ᵥ t))

private def flag [CommRing R] (L : Set (V R × V R)) : Prop :=
  ∃ X Y : A R, L = form X Y ∧ Xᵀ * Y = Yᵀ * X ∧ ∃ k : Fin 20, IsUnit (subframe k X Y).det

private lemma representative [CommRing R] [Fintype R] (X Y : A R) (s : Xᵀ * Y = Yᵀ * X)
    (c : C) (h : IsUnit (project c X Y)) : form X Y ∈ chart c := by
  classical obtain ⟨u, hu⟩ := h; let P := project c X Y; let Q := other c X Y
  let B := Q * (↑u⁻¹ : A R)
  have eq : B * P = Q := by
    change Q * ↑u⁻¹ * project c X Y = Q
    rw [← hu, Matrix.mul_assoc]; simp
  have hP : IsUnit P := ⟨u, hu⟩
  have sb : Bᵀ = B := by
    have z := changeSym c X Y s; change Pᵀ * Q = Qᵀ * P at z
    rw [← eq, transpose_mul, ← Matrix.mul_assoc] at z
    exact (((isUnit_transpose P).mpr hP).mul_right_inj.mp (hP.mul_left_inj.mp z)).symm
  have coordinates (t : V R) :
    low c (X *ᵥ t) (Y *ᵥ t) = P *ᵥ t ∧ high c (X *ᵥ t) (Y *ᵥ t) = Q *ᵥ t := by
    constructor <;> funext j <;> cases v : c j <;>
      simp [low, high, P, Q, project, other, Matrix.mulVec, dotProduct, v,
        Finset.sum_neg_distrib]
  refine mem_image.mpr ⟨read B, mem_univ _, ?_⟩; ext z; constructor
  · intro g; let t : V R := (↑u⁻¹ : A R) *ᵥ low c z.1 z.2
    have pt : P *ᵥ t = low c z.1 z.2 := by
      change project c X Y *ᵥ ((↑u⁻¹ : A R) *ᵥ low c z.1 z.2) = _
      rw [← hu, Matrix.mulVec_mulVec]; simp
    have l : low c (X *ᵥ t) (Y *ᵥ t) = low c z.1 z.2 := (coordinates t).1.trans pt
    have v : high c (X *ᵥ t) (Y *ᵥ t) = high c z.1 z.2 := by
      change high c z.1 z.2 = sym (read B) *ᵥ _ at g; rw [symRead B sb] at g
      rw [(coordinates t).2, ← eq, ← Matrix.mulVec_mulVec, pt]; exact g.symm
    exact ⟨t, (inverseC ..).symm.trans ((congrArg₂ (pair c) l v).trans (inverseC ..))⟩
  · rintro ⟨t, rfl⟩
    change high c (X *ᵥ t) (Y *ᵥ t) = sym (read B) *ᵥ low c (X *ᵥ t) (Y *ᵥ t)
    rw [(coordinates t).1, (coordinates t).2, symRead B sb, Matrix.mulVec_mulVec, eq]

private lemma complete [CommRing R] [Fintype R] {K : Type*} [Field K] (f : R →+* K)
    (unit : ∀ x, IsUnit x ↔ f x ≠ 0) (L : Set (V R × V R)) (h : flag L) : L ∈ atlas R := by
  classical obtain ⟨X, Y, rfl, s, k, hk⟩ := h
  have swap (X : A R) (Y : A R) (c : C) :
    (project c X Y).map f = project c (X.map f) (Y.map f) := by
    apply Matrix.ext
    intro i j; by_cases h : c i <;> simp [project, h]
  have lift (k : Fin 20) : (subframe k X Y).map f = subframe k (X.map f) (Y.map f) := by
    apply Matrix.ext; intro i j
    by_cases z : (trip k i).val < 3 <;> simp [subframe, stacked, z]
  have iso : (X.map f)ᵀ * (Y.map f) = (Y.map f)ᵀ * (X.map f) := by
    have e := congrArg (fun A : A R => A.map f) s
    simpa only [Matrix.map_mul, Matrix.transpose_map] using e
  by_contra hn
  have bad (c : C) : ¬IsUnit (project c X Y) := fun e =>
    hn (mem_biUnion.mpr ⟨c, mem_univ _, representative X Y s c e⟩)
  have zz (c : C) : (project c (X.map f) (Y.map f)).det = 0 := by
    rw [← swap, ←
      show f (project c X Y).det = ((project c X Y).map f).det from RingHom.map_det ..]
    by_contra neq; exact bad c ((isUnit_iff_isUnit_det _).mpr ((unit _).mpr neq))
  apply (unit _).mp hk
  rw [show f (subframe k X Y).det = ((subframe k X Y).map f).det from RingHom.map_det ..,
    lift]
  exact coverage _ _ iso zz k

private def direction : Fin 8 → C :=
  ![![false, false, false], ![true, false, false], ![false, true, false],
    ![true, true, false], ![false, false, true], ![true, false, true],
    ![false, true, true], ![true, true, true]]

private lemma directionAll : Function.Surjective direction := by decide +kernel

private lemma graphed [CommRing R] (c : C) (a : S R) : flag (graph c a) := by
  let z : C := fun _ => false; let X := changeM c z a; let Y := residual c z a
  have act (u : V R) : (basisPt c a u).val = (X *ᵥ u, Y *ᵥ u) := by
    have e := action c z a u
    exact
      Prod.ext ((show low z _ _ = (basisPt c a u).val.1 by rfl).symm.trans e.1)
        ((show high z _ _ = (basisPt c a u).val.2 by rfl).symm.trans e.2)
  refine ⟨X, Y, ?_, pairing c z a, ?_⟩
  · apply Set.ext; intro t; constructor
    · intro h; obtain ⟨u, e⟩ := (parametrization c a).surjective ⟨t, h⟩
      exact ⟨u, (act u).symm.trans (congrArg Subtype.val e)⟩
    · rintro ⟨u, rfl⟩; change (X *ᵥ u, Y *ᵥ u) ∈ graph c a; rw [← act]
      exact (basisPt c a u).property
  · obtain ⟨j, h⟩ := directionAll c
    change ∃ k, IsUnit ((subframe k (changeM c z a) (residual c z a)).det); rw [← h]
    fin_cases j
    · refine ⟨0, ?_⟩
      have e :
        subframe 0 (changeM (direction 0) z a) (residual (direction 0) z a) =
          (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : A R) :=
        by apply Matrix.ext; intro x y; fin_cases x <;> fin_cases y <;> rfl
      change
        IsUnit (subframe 0 (changeM (direction 0) z a) (residual (direction 0) z a)).det
      rw [e, detRows]; norm_num [volume]
    · refine ⟨10, ?_⟩
      have e :
        subframe 10 (changeM (direction 1) z a) (residual (direction 1) z a) =
          (!![0, 1, 0; 0, 0, 1; 1, 0, 0] : A R) :=
        by apply Matrix.ext; intro x y; fin_cases x <;> fin_cases y <;> rfl
      change
        IsUnit (subframe 10 (changeM (direction 1) z a) (residual (direction 1) z a)).det
      rw [e, detRows]; norm_num [volume]
    · refine ⟨5, ?_⟩
      have e :
        subframe 5 (changeM (direction 2) z a) (residual (direction 2) z a) =
          (!![1, 0, 0; 0, 0, 1; 0, 1, 0] : A R) :=
        by apply Matrix.ext; intro x y; fin_cases x <;> fin_cases y <;> rfl
      change
        IsUnit (subframe 5 (changeM (direction 2) z a) (residual (direction 2) z a)).det
      rw [e, detRows]; norm_num [volume]
    · refine ⟨16, ?_⟩
      have e :
        subframe 16 (changeM (direction 3) z a) (residual (direction 3) z a) =
          (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : A R) :=
        by apply Matrix.ext; intro x y; fin_cases x <;> fin_cases y <;> rfl
      change
        IsUnit (subframe 16 (changeM (direction 3) z a) (residual (direction 3) z a)).det
      rw [e, detRows]; norm_num [volume]
    · refine ⟨3, ?_⟩
      have e :
        subframe 3 (changeM (direction 4) z a) (residual (direction 4) z a) =
          (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : A R) :=
        by apply Matrix.ext; intro x y; fin_cases x <;> fin_cases y <;> rfl
      change
        IsUnit (subframe 3 (changeM (direction 4) z a) (residual (direction 4) z a)).det
      rw [e, detRows]; norm_num [volume]
    · refine ⟨14, ?_⟩
      have e :
        subframe 14 (changeM (direction 5) z a) (residual (direction 5) z a) =
          (!![0, 1, 0; 1, 0, 0; 0, 0, 1] : A R) :=
        by apply Matrix.ext; intro x y; fin_cases x <;> fin_cases y <;> rfl
      change
        IsUnit (subframe 14 (changeM (direction 5) z a) (residual (direction 5) z a)).det
      rw [e, detRows]; norm_num [volume]
    · refine ⟨9, ?_⟩
      have e :
        subframe 9 (changeM (direction 6) z a) (residual (direction 6) z a) =
          (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : A R) :=
        by apply Matrix.ext; intro x y; fin_cases x <;> fin_cases y <;> rfl
      change
        IsUnit (subframe 9 (changeM (direction 6) z a) (residual (direction 6) z a)).det
      rw [e, detRows]; norm_num [volume]
    · refine ⟨19, ?_⟩
      have e :
        subframe 19 (changeM (direction 7) z a) (residual (direction 7) z a) =
          (!![1, 0, 0; 0, 1, 0; 0, 0, 1] : A R) :=
        by apply Matrix.ext; intro x y; fin_cases x <;> fin_cases y <;> rfl
      change
        IsUnit (subframe 19 (changeM (direction 7) z a) (residual (direction 7) z a)).det
      rw [e, detRows]; norm_num [volume]

private lemma atlasIff [CommRing R] [Fintype R] {K : Type*} [Field K] (f : R →+* K)
    (unit : ∀ x, IsUnit x ↔ f x ≠ 0) (L : Set (V R × V R)) : L ∈ atlas R ↔ flag L := by
  classical constructor
  · intro h; obtain ⟨c, _, hc⟩ := mem_biUnion.mp h; obtain ⟨a, _, rfl⟩ := mem_image.mp hc
    exact graphed c a
  · exact complete f unit L

private lemma scoreFib (b : P) (k : ℕ) :
    (univ.filter (fun a : S (W b) => score a = k)).card =
      (p b) ^ 6 * (univ.filter (fun a : S (K b) => score a = k)).card := by
  classical let f (q : S (K b) × S (K b)) : S (W b) := fun j => join b (q.2 j) (q.1 j)
  have hr (x y : S (K b)) : mapS (red b) (f (x, y)) = y := by
    funext j
    exact ((expand b).1 _ _).1
  have hd (x y : S (K b)) : mapS (digit b) (f (x, y)) = x := by
    funext j
    exact ((expand b).1 _ _).2
  have inj : Function.Injective f := by
    intro ⟨a, c⟩ ⟨b', d⟩ e; apply Prod.ext
    · exact (hd a c).symm.trans ((congrArg (mapS (digit b)) e).trans (hd b' d))
    · exact (hr a c).symm.trans ((congrArg (mapS (red b)) e).trans (hr b' d))
  let low := univ.filter (fun a : S (K b) => score a = k)
  have e :
    univ.filter (fun a : S (W b) => score a = k) =
      ((univ : Finset (S (K b))) ×ˢ low).image f := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_product, low, scoreRed]
    constructor
    · intro h; refine ⟨(mapS (digit b) a, mapS (red b) a), h, ?_⟩; funext j
      exact (expand b).2.1 _
    · rintro ⟨⟨x, y⟩, hy, rfl⟩; rwa [hr]
  rw [e, card_image_of_injective _ inj, card_product, card_univ]
  change Fintype.card (Fin 6 → K b) * _ = _
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma highCount (b : P) (k : Fin 9) :
    (stratum (R := W b) k.val).card = (p b) ^ 6 * histogram b k.val := by
  by_cases e : k.val = 0
  · rw [e, noEmpty, card_empty]; fin_cases b <;> rfl
  · have a := doubleCount (R := W b) k.val; rw [scoreFib] at a
    have z := doubleCount (R := K b) k.val; rw [lowCount] at z
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero e)
    calc
      _ = 8 * ((p b) ^ 6 * (univ.filter (fun a : S (K b) => score a = k.val)).card) := a
      _ = (p b) ^ 6 * (8 * (univ.filter (fun a : S (K b) => score a = k.val)).card) := by
        ring
      _ = _ := by rw [← z]; ring

private lemma allProjections [CommRing R] [Fintype R] (L : Set (V R × V R))
    (a : L ∈ atlas R) (d : C) : L ∈ chart d ↔ Function.Bijective (proj d L) := by
  classical obtain ⟨c, _, hc⟩ := mem_biUnion.mp a; obtain ⟨T, _, rfl⟩ := mem_image.mp hc
  rw [chartIff]; let e := parametrization c T
  have z : (proj d (graph c T)) ∘ ⇑e = (changeM c d T).mulVec :=
    funext fun x => (action c d T x).1
  constructor
  · intro h; apply (Function.Bijective.of_comp_iff _ e.bijective).mp; rw [z]
    exact ⟨Matrix.mulVec_injective_of_isUnit h, Matrix.mulVec_surjective_iff_isUnit.mpr h⟩
  · intro h; have j := h.comp e.bijective; rw [z] at j
    exact Matrix.mulVec_surjective_iff_isUnit.mp j.2

private lemma projCount [CommRing R] [Fintype R] (L : Set (V R × V R)) (h : L ∈ atlas R) :
    how L = Nat.card { d : C // Function.Bijective (proj d L) } := by
  classical let T := univ.filter (fun d : C => L ∈ chart d)
  have e : how L = T.card := by unfold how; apply congrArg Finset.card; ext c; simp [T]
  rw [e, ← Nat.card_eq_finsetCard]; apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun x => by simp [T, allProjections L h])

private lemma fullMinor (b : P) (s : J → Fin 6) (X Y : A (W b)) :
    IsUnit (Matrix.det (fun i => stacked X Y (s i))) ↔
      IsUnit (Matrix.det (fun i => stacked (X.map (red b)) (Y.map (red b)) (s i))) := by
  rw [(expand b).2.2]; let M : A (W b) := fun i => stacked X Y (s i)
  have e : M.map (red b) = (fun i => stacked (X.map (red b)) (Y.map (red b)) (s i)) := by
    apply Matrix.ext; intro i j
    change red b (stacked X Y (s i) j) = stacked (X.map (red b)) (Y.map (red b)) (s i) j
    by_cases z : (s i).val < 3 <;> simp [stacked, z]
  change IsUnit (red b M.det) ↔ _; rw [RingHom.map_det (red b) M]
  change IsUnit (M.map (red b)).det ↔ _; rw [e]

/-- **Genus-three Siegel flags at levels two, three, four and nine.**
Use the alternating form $\langle(x,y),(u,v)\rangle=x^{\mathsf T}v-y^{\mathsf T}u$
on $R^3\oplus R^3$. A rank-three Lagrangian summand has a basis
$\begin{pmatrix}X\\Y\end{pmatrix}$ with $X^{\mathsf T}Y=Y^{\mathsf T}X$ and at least
one unit maximal minor. For each of the eight choices of one coordinate in
each symplectic pair, project the summand to those three coordinates. Count
the projections that are isomorphisms, or equivalently have unit determinant.

For exactly $k=1,2,3,4,5,6,7,8$ isomorphisms, the respective numbers of
summands over $\mathbf F_2$ are $8,24,32,22,24,24,0,1$. Over $\mathbf F_3$
they are $8,48,128,136,256,320,192,32$. Over $\mathbf Z/4$ multiply the first
counts by $64$; over $\mathbf Z/9$ multiply the second by $729$. Each residue
summand lifts in exactly $p^6$ ways and every maximal minor is a unit exactly
when its reduction is nonzero. In one chart a symmetric matrix has six free
entries. Counting the same summand once per invertible projection gives the
incidence counts without distinguishing bases of a summand.

Source: A. Caraiani,
[*Lecture notes on perfectoid Shimura varieties*](https://swc-math.github.io/aws/2017/2017CaraianiNotes.pdf#page=44),
expanded version of the 2017 Arizona Winter School lecture notes, §5.1, p. 44. The isotropic
flag variety motivates the finite split model; the incidence numbers and the lift counts are
derived here. -/
public theorem
  chart_incidence_of_genus_three_siegel_flags_at_levels_two_three_four_and_nine
    (b : Fin 2) :
    let p := (![1, 2] : Fin 2 → ℕ) b + 1
    let n : ℕ := (if b = 0 then 3 else 8) + 1
    let K := ZMod p
    let W := ZMod n
    let f := ZMod.castHom (show p ∣ n by fin_cases b <;> decide) K
    let vv (R : Type) := Fin 3 → R
    let mm (R : Type) := Matrix (Fin 3) (Fin 3) R
    let columnAt (R : Type) (X Y : mm R) (i : Fin 6) : vv R :=
      if i.val < 3 then X (Fin.ofNat 3 i.val) else Y (Fin.ofNat 3 (i.val - 3))
    let flag (R : Type) [CommRing R] (L : Set (vv R × vv R)) :=
      ∃ X Y : mm R,
        L = Set.range (fun u : vv R => (X *ᵥ u, Y *ᵥ u)) ∧
          Xᵀ * Y = Yᵀ * X ∧
            ∃ j : Fin 20,
              IsUnit
                (Matrix.det
                  (fun i : Fin 3 =>
                    columnAt R X Y
                      ((![![0, 1, 2], ![0, 1, 3], ![0, 1, 4], ![0, 1, 5], ![0, 2, 3],
                            ![0, 2, 4], ![0, 2, 5], ![0, 3, 4], ![0, 3, 5], ![0, 4, 5],
                            ![1, 2, 3], ![1, 2, 4], ![1, 2, 5], ![1, 3, 4], ![1, 3, 5],
                            ![1, 4, 5], ![2, 3, 4], ![2, 3, 5], ![2, 4, 5], ![3, 4, 5]] :
                          Fin 20 → Fin 3 → Fin 6)
                        j i)))
    let hits (R : Type) (L : Set (vv R × vv R)) :=
      Nat.card
        { c : Fin 3 → Bool //
          Function.Bijective
            (fun u : ↥L => fun i => if c i then u.val.2 i else u.val.1 i) }
    let number (k : ℕ) : ℕ :=
      (if b = 0 then #[0, 8, 24, 32, 22, 24, 24, 0, 1]
          else #[0, 8, 48, 128, 136, 256, 320, 192, 32]).getD
        k 0
    let red (L : Set (vv W × vv W)) := (fun u : vv W × vv W => (f ∘ u.1, f ∘ u.2)) '' L
    ∃ (U : Finset (Set (vv K × vv K))) (T : Finset (Set (vv W × vv W))),
      (∀ L, L ∈ U ↔ flag K L) ∧
        (∀ L, L ∈ T ↔ flag W L) ∧
          (∀ k : Fin 9,
              Nat.card { L : ↥U // hits K L.val = k.val } = number k.val ∧
                Nat.card { L : ↥T // hits W L.val = k.val } = p ^ 6 * number k.val) ∧
            (∀ L ∈ U, Nat.card { Q : ↥T // red Q.val = L } = p ^ 6) ∧
              ∀ (g : Fin 3 → Fin 6) (X Y : mm W),
                IsUnit (Matrix.det (fun i => columnAt W X Y (g i))) ↔
                  IsUnit (Matrix.det (fun i => columnAt K (X.map f) (Y.map f) (g i))) := by
  intro p n K W f vv mm atC flag hits number red
  have ok :
    ∀ x : SiegelFlagCharts.K b, IsUnit x ↔ (RingHom.id (SiegelFlagCharts.K b)) x ≠ 0 :=
    fun _ => isUnit_iff_ne_zero
  have ok' : ∀ x : SiegelFlagCharts.W b, IsUnit x ↔ SiegelFlagCharts.red b x ≠ 0 :=
    fun x => ((expand b).2.2 x).trans isUnit_iff_ne_zero
  refine
    ⟨atlas K, atlas W, atlasIff _ ok, atlasIff _ ok', ?_, fun L h => lifts b h,
      fullMinor b⟩
  have cnt (R : Type) [CommRing R] [Fintype R] (k : ℕ) :
    Nat.card { L : ↥(atlas R) // hits R L.val = k } = (stratum (R := R) k).card := by
    classical rw [← Nat.card_eq_finsetCard]; apply Nat.card_congr
    refine
      ⟨fun L =>
        ⟨L.val.val,
          mem_filter.mpr ⟨L.val.property, (projCount _ L.val.property).trans L.property⟩⟩,
        fun L =>
        ⟨⟨L.val, (mem_filter.mp L.property).1⟩,
          (projCount _ (mem_filter.mp L.property).1).symm.trans
            (mem_filter.mp L.property).2⟩,
        fun _ => rfl, fun _ => rfl⟩
  intro k; rw [cnt, cnt]; exact ⟨lowCount b k, highCount b k⟩


end SiegelFlagCharts
