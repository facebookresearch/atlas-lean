/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Tactic

/-!
# Dense finite-index subgroups of the absolute Galois group of the rationals

## References

* J. S. Milne, *Fields and Galois Theory*, Proposition 7.29 and Remark 7.30.
-/
namespace IntermediateField
open Polynomial Module
open scoped IntermediateField
noncomputable section
private abbrev Qbar :=
  AlgebraicClosure ℚ

private abbrev V :=
  Option Nat.Primes

private def rad : V → ℚ
  | none => -1
  | some p => (p.val : ℚ)

private def rt (v : V) : Qbar :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qbar (rad v)) (by decide : 0 < 2)).choose

private lemma nz (v : V) : rad v ≠ 0 := by
  cases v with
  | none => norm_num [rad]
  | some p => change (p.val : ℚ) ≠ 0; exact_mod_cast p.prop.ne_zero

private lemma sq (v : V) : rt v ^ 2 = (rad v : Qbar) :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qbar (rad v))
      (by decide : 0 < 2)).choose_spec

private lemma rn (v : V) : rt v ≠ 0 := by
  intro e; have h := sq v; rw [e] at h
  exact (nz v) (by exact_mod_cast (by simpa using h.symm : (rad v : Qbar) = 0))

private def bad (b : ℚ) : V → Prop
  | none => b < 0
  | some p => ¬Even (padicValRat p.val b)

private def ok (S : Finset V) (b : ℚ) :=
  ∀ v, bad b v → v ∈ S

private lemma toggle (v w : V) (b : ℚ) (bn : b ≠ 0) :
    bad (b / rad v) w ↔ if w = v then ¬bad b w else bad b w := by
  classical
    cases w with
  | none =>
    cases v with
    | none =>
      simp only [bad, rad, div_neg, div_one, neg_lt_zero, ite_true]
      rcases lt_or_gt_of_ne bn with h | h <;> simp [h, not_lt.mpr h.le]
    | some p =>
      have hp : (0 : ℚ) < p.val := by exact_mod_cast p.prop.pos
      simp [bad, rad, div_neg_iff, hp, hp.not_gt]
  | some p =>
    let pf : Fact p.val.Prime := ⟨p.prop⟩
    cases v with
    | none => simp [bad, rad, div_neg]
    | some q =>
      change (¬Even (padicValRat p.val (b / rad (some q)))) ↔ _
      rw [padicValRat.div bn (nz _)]; by_cases eq : p = q
      · subst q
        simp only [rad, padicValRat.self p.prop.one_lt, ite_true, bad, not_not,
          Int.even_iff]
        omega
      · have nd : ¬p.val ∣ q.val := fun h =>
          eq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp h))
        simp [rad, bad, padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd nd, eq]

private lemma badRad (v w : V) : bad (rad v) w ↔ w = v := by
  cases v with
  | none => cases w <;> simp [rad, bad]
  | some p =>
    cases w with
    | none => simp [bad, rad]
    | some q =>
      by_cases eq : q = p
      · subst q; simp [rad, bad, padicValRat.self p.prop.one_lt]
      · have nd : ¬q.val ∣ p.val := fun h =>
          eq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp h))
        simp [rad, bad, eq, padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd nd]

private lemma insertOK (S : Finset V) (j : V) (b : ℚ) (bn : b ≠ 0) :
    ok (insert j S) b ↔ ok S b ∨ ok S (b / rad j) := by
  classical
  constructor
  · intro H; by_cases c : bad b j
    · right; intro w h; rw [toggle _ _ _ bn] at h; by_cases e : w = j
      · subst w; simp [c] at h
      · exact (Finset.mem_insert.mp (H w (by simpa [e] using h))).resolve_left e
    · left; intro w h
      exact (Finset.mem_insert.mp (H w h)).resolve_left (fun e => c (e ▸ h))
  · rintro (h | h) w hw
    · exact Finset.mem_insert_of_mem (h w hw)
    · by_cases e : w = j
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact
          Finset.mem_insert_of_mem (h w ((toggle _ _ _ bn).mpr (by simpa [e] using hw)))

private abbrev fieldAt (S : Finset V) :=
  adjoin ℚ (rt '' (S : Set V))

private def has (F : IntermediateField ℚ Qbar) (b : ℚ) :=
  ∃ w ∈ F, w ^ 2 = (b : Qbar)

private lemma quadraticStep (F : IntermediateField ℚ Qbar) (r : Qbar) (d : ℚ) (hd : d ≠ 0)
    (hr : r ^ 2 = (d : Qbar)) (out : ¬has F d) :
    let E := F⟮r⟯
    finrank F E = 2 ∧ ∀ b : ℚ, has (E.restrictScalars ℚ) b ↔ has F b ∨ has F (b / d) := by
  intro E
  have no : r ∉ F := fun h => out ⟨r, h, hr⟩
  let D : F := algebraMap ℚ F d; let f : F[X] := X ^ 2 - C D
  have ir : Irreducible f :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two
      (fun w e => out ⟨w, w.prop, by exact_mod_cast congrArg Subtype.val e⟩)
  have ev : aeval r f = 0 := by simp [f, hr, D]
  have ii : IsIntegral F r := ⟨f, monic_X_pow_sub_C _ (by decide), ev⟩
  let P := adjoin.powerBasis ii
  have d2 : finrank F E = 2 := by
    rw [adjoin.finrank ii, ←
      minpoly.eq_of_irreducible_of_monic ir ev (monic_X_pow_sub_C _ (by decide)),
      natDegree_X_pow_sub_C]
  have repr (w : E) : ∃ a c : F, (w : Qbar) = a + c * r := by
    obtain ⟨g, deg, e⟩ := P.exists_eq_aeval w
    have dd : P.dim = 2 := P.finrank.symm.trans d2; rw [dd] at deg
    use g.coeff 0, g.coeff 1
    have exp :=
      eval₂_eq_sum_range' (p := g) (n := 2) (f := algebraMap F E) (x := P.gen) (by omega)
    rw [e, aeval_def, exp]; simp [Finset.sum_range_succ, P]
  refine ⟨d2, ?_⟩; intro b; constructor
  · rintro ⟨w, hw, h⟩; obtain ⟨a, c, e⟩ := repr ⟨w, hw⟩
    change w = (a : Qbar) + c * r at e
    have ac : (a : Qbar) = 0 ∨ (c : Qbar) = 0 := by
      by_contra! np; apply no
      have n : 2 * (a : Qbar) * c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) np.1) np.2
      have form :
        r =
          ((b : Qbar) - (a : Qbar) ^ 2 - (c : Qbar) ^ 2 * (d : Qbar)) /
            (2 * (a : Qbar) * (c : Qbar)) := by
        apply (eq_div_iff n).mpr; rw [e] at h
        linear_combination h - (c : Qbar) ^ 2 * hr
      rw [form]
      exact
        F.div_mem
          (F.sub_mem (F.sub_mem (F.algebraMap_mem b) (F.toSubalgebra.pow_mem a.prop 2))
            (F.mul_mem (F.toSubalgebra.pow_mem c.prop 2) (F.algebraMap_mem d)))
          (F.mul_mem (F.mul_mem (F.natCast_mem 2) a.prop) c.prop)
    rcases ac with ha | hc
    · right; use c, c.prop; push_cast; apply (eq_div_iff (by exact_mod_cast hd)).mpr
      rw [e, ha, zero_add, mul_pow, hr] at h; exact h
    · left; exact ⟨a, a.prop, by simpa [e, hc] using h⟩
  · have incl (v : Qbar) (hv : v ∈ F) : v ∈ E := E.algebraMap_mem (⟨v, hv⟩ : F)
    rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩)
    · exact ⟨v, incl v hv, h⟩
    · exact
        ⟨v * r, E.mul_mem (incl v hv) (mem_adjoin_simple_self F r), by
          rw [mul_pow, h, hr]; push_cast; field_simp⟩

private lemma classify (S : Finset V) :
    finrank ℚ (fieldAt S) = 2 ^ S.card ∧ ∀ b : ℚ, b ≠ 0 → (has (fieldAt S) b ↔ ok S b) := by
  induction S using Finset.induction_on with
  | empty =>
    have f : fieldAt ∅ = ⊥ := by simp [fieldAt]
    rw [f]; refine ⟨by simp, ?_⟩; intro b bn
    have h : has ⊥ b ↔ IsSquare b := by
      constructor
      · rintro ⟨w, ⟨a, rfl⟩, e⟩; change (a : Qbar) ^ 2 = (b : Qbar) at e
        exact
          ⟨a, by
            exact_mod_cast
              (by simpa only [pow_two] using e.symm : (b : Qbar) = (a : Qbar) * a)⟩
      · rintro ⟨a, e⟩
        exact
          ⟨a, ⟨a, rfl⟩, by
            exact_mod_cast (by simpa only [pow_two] using e.symm : a ^ 2 = b)⟩
    rw [h, Rat.isSquare_iff_even_factorization]; constructor
    · rintro ⟨pos, ev⟩ (w | w) hw
      · exact (pos.not_gt hw).elim
      · exact (hw (ev w.val w.prop)).elim
    · intro H
      refine ⟨le_of_not_gt (fun v => Finset.notMem_empty none (H none v)), fun p hp => ?_⟩
      by_contra odd
      exact Finset.notMem_empty (some (⟨p, hp⟩ : Nat.Primes)) (H (some ⟨p, hp⟩) odd)
  | @insert j S hj ih =>
    let F := fieldAt S
    have o : ¬has F (rad j) := fun h => hj ((ih.2 _ (nz j)).mp h j ((badRad ..).mpr rfl))
    let E := F⟮rt j⟯
    have eq : fieldAt (insert j S) = E.restrictScalars ℚ := by
      rw [restrictScalars_adjoin_eq_sup]; change adjoin ℚ _ = adjoin ℚ _ ⊔ adjoin ℚ _
      rw [← adjoin_union]; congr 1; ext w; simp [Set.mem_image, Set.mem_insert_iff]
    obtain ⟨dim, rec⟩ := quadraticStep F (rt j) (rad j) (nz j) (sq j) o
    rw [eq]
    refine
      ⟨?_, fun b bn =>
        (rec b).trans
          ((or_congr (ih.2 b bn) (ih.2 _ (div_ne_zero bn (nz j)))).trans
            (insertOK S j b bn).symm)⟩
    change finrank ℚ E = _
    rw [← Module.finrank_mul_finrank ℚ F E, dim, show finrank ℚ F = 2 ^ S.card from ih.1,
      Finset.card_insert_of_notMem hj, pow_succ]

private lemma normalEach (S : Finset V) : Normal ℚ (fieldAt S) := by
  induction S using Finset.induction_on with
  | empty => rw [show fieldAt ∅ = ⊥ by simp [fieldAt]]; infer_instance
  | @insert j S _
    ih =>
    have id : fieldAt (insert j S) = fieldAt S ⊔ ℚ⟮rt j⟯ := by
      rw [fieldAt, fieldAt, ← adjoin_union]; congr 1; ext w; simp [Set.image_insert_eq]
    have sing : fieldAt { j } = ℚ⟮rt j⟯ := by simp [fieldAt]
    have dim := (classify { j }).1; rw [sing, Finset.card_singleton, pow_one] at dim
    let quad : Algebra.IsQuadraticExtension ℚ ℚ⟮rt j⟯ := ⟨dim⟩
    let ns : Normal ℚ ℚ⟮rt j⟯ := inferInstance
    rw [id]; infer_instance

private abbrev root (S : Finset V) (i : S) : fieldAt S :=
  ⟨rt i, subset_adjoin ℚ _ ⟨i, i.prop, rfl⟩⟩

private lemma uniq (S : Finset V) (e : S → Bool) :
    ∃! σ : fieldAt S ≃ₐ[ℚ] fieldAt S,
      ∀ j : S, σ (root S j) = if e j then -(root S j) else root S j := by
  classical
  let K := fieldAt S; let A := K ≃ₐ[ℚ] K
  let :=
    FiniteDimensional.of_finrank_pos (K := ℚ) (V := K)
      (by rw [show finrank ℚ K = _ from (classify S).1]; positivity)
  let gal : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, normalEach S⟩
  let signs (σ : A) (v : S) : Bool := decide (σ (root S v) = -root S v)
  have non (j : S) : root S j ≠ 0 := fun eq => rn j (congrArg Subtype.val eq)
  have table (σ : A) (v : S) : σ (root S v) = if signs σ v then -root S v else root S v := by
    have rr : root S v ^ 2 = algebraMap ℚ K (rad v) := Subtype.ext (sq _)
    have eq : σ (root S v) ^ 2 = (root S v) ^ 2 := by
      rw [← map_pow, rr, AlgEquiv.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with g | g <;> simp [signs, g]
  have inj : Function.Injective signs := by
    intro g h eq; apply AlgEquiv.coe_toAlgHom_injective; apply adjoin_algHom_ext
    rintro _ ⟨v, hv, rfl⟩; let i : S := ⟨v, hv⟩; change g (root S i) = h (root S i)
    rw [table g, table h, eq]
  have card : Nat.card A = Nat.card (S → Bool) := by
    rw [IsGalois.card_aut_eq_finrank, (classify S).1]; simp
  let := Fintype.ofFinite A
  have onto :=
    ((Fintype.bijective_iff_injective_and_card signs).mpr
        ⟨inj, by simpa only [Fintype.card_eq_nat_card] using card⟩).2
  obtain ⟨g, hg⟩ := onto e; refine ⟨g, fun v => by rw [← hg]; exact table .., ?_⟩
  intro h hh; apply inj; rw [hg]; funext v; specialize hh v; cases he : e v
  · have pos : h (root S v) = root S v := by
      simpa only [he, Bool.false_eq_true, ite_false] using hh
    simp only [signs, pos, decide_eq_false_iff_not]
    exact Ne.symm (neg_ne_self.mpr (non v))
  · have neg : h (root S v) = -root S v := by simpa only [he, ite_true] using hh
    simp only [signs, neg, decide_true]

private abbrev G :=
  Gal(Qbar/ℚ)

private abbrev P2 :=
  ZMod 2

local instance rationalSignDiscreteTopology : TopologicalSpace P2 :=
  ⊥

local instance rationalSignIsDiscrete : DiscreteTopology P2 :=
  ⟨rfl⟩

private noncomputable def bit (g : G) (v : V) : P2 := by
  classical exact if g (rt v) = rt v then 0 else 1

private lemma alternatives (g : G) (v : V) : g (rt v) = rt v ∨ g (rt v) = -rt v := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp; rw [← map_pow, sq, map_ratCast]

private noncomputable def signMap : G →* Multiplicative (V → P2)
    where
  toFun g := Multiplicative.ofAdd (bit g)
  map_one' := by apply Multiplicative.toAdd.injective; funext v; simp [bit]
  map_mul' g h := by
    apply Multiplicative.toAdd.injective; funext v
    change bit (g * h) v = bit g v + bit h v; have nz := neg_ne_self.mpr (rn v)
    rcases alternatives g v with a | a <;> rcases alternatives h v with b | b <;>
      simp [bit, AlgEquiv.mul_apply, a, b, nz, show (1 : P2) + 1 = 0 by decide]

private lemma bitContinuous (v : V) : Continuous (fun g : G => bit g v) := by
  classical
  have h := stabilizer_isOpen_of_isIntegral (K := ℚ) (rt v)
  have c := (⟨MulAction.stabilizer G (rt v), h⟩ : OpenSubgroup G).isClosed
  change
    Continuous (fun g : G => if g ∈ MulAction.stabilizer G (rt v) then (0 : P2) else 1)
  exact
    continuous_const.if
      (by
        rw [(show IsClopen {x : G | x ∈ MulAction.stabilizer G (rt v)} from
              ⟨c, h⟩).frontier_eq]
        simp)
      continuous_const

private lemma realize (S : Finset V) (a : V → P2) : ∃ g : G, ∀ v ∈ S, bit g v = a v := by
  classical
  let K := fieldAt S; let normalK := normalEach S
  obtain ⟨h, hh, _⟩ := uniq S (fun v => decide (a v.val ≠ 0))
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := K) Qbar h
  refine ⟨g, ?_⟩; intro v hv; let j : S := ⟨v, hv⟩
  have eq := AlgEquiv.restrictNormal_commutes g K (root S j)
  change
    (algebraMap K Qbar) ((AlgEquiv.restrictNormalHom K g) (root S j)) = g (rt v) at eq
  rw [hg, hh] at eq
  have binary : ∀ t : P2, t = 0 ∨ t = 1 := by decide
  have vm : algebraMap K Qbar (root S j) = rt v := rfl
  rcases binary (a v) with z | z
  · have hz : decide (a j.val ≠ 0) = false := by change decide (a v ≠ 0) = false; simp [z]
    rw [hz] at eq; simp only [Bool.false_eq_true, ite_false, vm] at eq
    simp [bit, eq.symm, z]
  · have hz : decide (a j.val ≠ 0) = true := by
      change decide (a v ≠ 0) = true; rw [z]
      decide
    rw [hz] at eq; simp only [ite_true, map_neg, vm] at eq
    simp [bit, eq.symm, neg_ne_self.mpr (rn v), z]

private lemma signOnto : Function.Surjective signMap := by
  intro b; let a := Multiplicative.toAdd b
  let t (s : Finset V) : Set G := {g | ∀ v ∈ s, bit g v = a v}
  have cl (s) : IsClosed (t s) := by
    rw [show t s = ⋂ v ∈ s, {g : G | bit g v = a v} by
    ext g; simp [t]]
    exact
      isClosed_iInter fun v =>
        isClosed_iInter fun _ => isClosed_eq (bitContinuous v) continuous_const
  have ne (s) : (t s).Nonempty := realize s a
  have dr : Directed (· ⊇ ·) t := fun s u =>
    ⟨s ∪ u, fun _ h i hi => h i (Finset.mem_union_left _ hi), fun _ h i hi =>
      h i (Finset.mem_union_right _ hi)⟩
  obtain ⟨g, hg⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t dr ne
      (fun s => (cl s).isCompact) cl
  exact
    ⟨g,
      Multiplicative.toAdd.injective
        (funext fun i => Set.mem_iInter.mp hg { i } i (Finset.mem_singleton_self _))⟩

private lemma signCont : Continuous signMap :=
  continuous_pi fun i => bitContinuous i

open Filter Topology Function

private lemma binary (b : P2) : b = 0 ∨ b = 1 :=
  (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b

private lemma limiting (b : ℕ → P2) : ∃ x, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), b n = x := by
  rcases
    Ultrafilter.eventually_or.mp
      (Eventually.of_forall fun n => binary (b n) :
        ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), b n = 0 ∨ b n = 1) with
    h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

private noncomputable def ul (b : ℕ → P2) : P2 :=
  (limiting b).choose

private lemma ulEq {b : ℕ → P2} {v : P2}
    (hv : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), b n = v) : ul b = v := by
  obtain ⟨n, h, k⟩ := ((limiting b).choose_spec.and hv).exists; exact h.symm.trans k

private noncomputable def ix : ℕ × ℕ ≃ V :=
  Classical.choice nonempty_equiv_of_countable

private noncomputable def along (a : ℕ → ℕ) : (V → P2) →+ P2
    where
  toFun f := ul (fun n => f (ix (n, a n)))
  map_zero' := ulEq (Eventually.of_forall fun _ => rfl)
  map_add' f
    g := by
    apply ulEq
    filter_upwards [(limiting (fun n => f (ix (n, a n)))).choose_spec,
      (limiting (fun n => g (ix (n, a n)))).choose_spec] with n h k
    exact congrArg₂ (· + ·) h k

private lemma along_const_on (w : V → P2) (a : ℕ → ℕ) {x : P2}
    (h : ∀ᶠ n in atTop, w (ix (n, a n)) = x) : along a w = x :=
  ulEq (h.filter_mono Nat.hyperfilter_le_atTop)

private lemma signDense {W : Type*} [AddGroup W] (f : (V → P2) →+ W)
    (van : ∀ b : V → P2, (Function.support b).Finite → f b = 0) :
    Dense (((f.toMultiplicative.comp signMap).ker : Set G)) := by
  classical
  let h := f.toMultiplicative.comp signMap; let U := h.ker.topologicalClosure
  let J := U.map signMap
  have cl : IsClosed (J : Set (Multiplicative (V → P2))) :=
    signCont.isClosedMap _ h.ker.isClosed_topologicalClosure
  have dense : Dense (J : Set (Multiplicative (V → P2))) := by
    apply dense_iff_inter_open.mpr; rintro B op ⟨b, hb⟩
    change IsOpen (X := V → P2) B at op
    obtain ⟨I, u, hi, hu⟩ := isOpen_pi_iff.mp op b hb
    let w (i : V) : P2 := if i ∈ I then b.toAdd i else 0
    have wh : (Function.support w).Finite :=
      I.finite_toSet.subset fun i si => by
        change i ∈ I; by_contra neg
        exact si (by simp [w, neg])
    obtain ⟨g, hg⟩ := signOnto (Multiplicative.ofAdd w)
    refine
      ⟨Multiplicative.ofAdd w, hu (fun i hx => ?_), g,
        Subgroup.le_topologicalClosure _ (show g ∈ h.ker from ?_), hg⟩
    · change i ∈ I at hx; change w i ∈ u i; rw [show w i = b.toAdd i by
      simp [w, hx]]
      exact (hi i hx).2
    · change f.toMultiplicative (signMap g) = 1; rw [hg]; exact van w wh
  have full : J = ⊤ := SetLike.ext' (cl.closure_eq.symm.trans dense.closure_eq)
  have ker : signMap.ker ≤ U := fun x hx =>
    Subgroup.le_topologicalClosure _
      (show x ∈ h.ker by
        change f.toMultiplicative (signMap x) = 1
        rw [show signMap x = 1 from hx, map_one])
  have all : U = ⊤ := by
    rw [← Subgroup.comap_map_eq_self ker, show U.map signMap = ⊤ from full,
      Subgroup.comap_top]
  rw [dense_iff_closure_eq]; exact congrArg SetLike.coe all

private lemma finiteVanish (w : V → P2) (h : (Function.support w).Finite) (a : ℕ → ℕ) :
    along a w = 0 := by
  apply along_const_on; rw [← Nat.cofinite_eq_atTop]; apply Filter.eventually_cofinite.mpr
  have inj : Injective (fun n => ix (n, a n)) := fun i j e =>
    congrArg Prod.fst (ix.injective e)
  exact h.preimage inj.injOn

private noncomputable def nMap (n : ℕ) : (V → P2) →+ (Fin n → P2) :=
  AddMonoidHom.pi fun i => along (fun _ => i.val)

private lemma nOnto (n : ℕ) : Surjective (nMap n) := by
  intro y; let w (i : V) : P2 := if h : (ix.symm i).2 < n then y ⟨_, h⟩ else 0
  exact
    ⟨w,
      funext fun j =>
        along_const_on w _ (Eventually.of_forall fun i => by simp [w, j.isLt])⟩

private lemma idx {T : Type*} [Group T] (f : G →* T) (h : Surjective f) :
    f.ker.index = Nat.card T :=
  Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f h).toEquiv

private lemma notOpen {T : Type*} [Group T] [Nontrivial T] (f : G →* T) (h : Surjective f)
    (d : Dense (f.ker : Set G)) : ¬IsOpen (f.ker : Set G) := by
  intro op; have cl := (⟨f.ker, op⟩ : OpenSubgroup G).isClosed
  have all : (f.ker : Set G) = Set.univ := cl.closure_eq.symm.trans d.closure_eq
  obtain ⟨y, hy⟩ := exists_ne (1 : T); obtain ⟨x, rfl⟩ := h y
  exact hy (show x ∈ f.ker by change x ∈ (f.ker : Set G); rw [all]; trivial)

private noncomputable def path (b : ℕ → Bool) (n : ℕ) : ℕ :=
  Encodable.encode (List.ofFn (fun j : Fin n => b j.val))

private noncomputable def branchChar (b : ℕ → Bool) : G →* Multiplicative P2 :=
  (along (path b)).toMultiplicative.comp signMap

private lemma branchOnto (b) : Surjective (branchChar b) := by
  intro y
  obtain ⟨g, hg⟩ := signOnto (Multiplicative.ofAdd (fun _ => y.toAdd))
  exact
    ⟨g, by
      change (along _).toMultiplicative (signMap g) = _; rw [hg]
      exact along_const_on _ _ (Eventually.of_forall fun _ => rfl)⟩

private lemma branchInj : Injective (fun b => (branchChar b).ker) := by
  classical
  intro b c eq; by_contra ne
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ c j := by simpa only [not_forall] using mt funext ne
  have diverge : ∀ᶠ n in atTop, path b n ≠ path c n := by
    filter_upwards [eventually_gt_atTop j] with n hn; intro h
    have he := Encodable.encode_injective h; have val := List.ofFn_injective he
    exact hj (congrFun val ⟨j, hn⟩)
  let w (v : V) : P2 := if (ix.symm v).2 = path b (ix.symm v).1 then 1 else 0
  have a : along (path b) w = 1 :=
    along_const_on _ _ (Eventually.of_forall fun n => by simp [w])
  have z : along (path c) w = 0 :=
    along_const_on _ _ (diverge.mono fun n hn => by simp [w, hn.symm])
  obtain ⟨g, hg⟩ := signOnto (Multiplicative.ofAdd w)
  have hg0 : g ∈ (branchChar c).ker := by
    change (along _).toMultiplicative (signMap g) = 1; rw [hg]; exact z
  change (branchChar b).ker = (branchChar c).ker at eq; rw [← eq] at hg0
  change (along _).toMultiplicative (signMap g) = 1 at hg0; rw [hg] at hg0
  exact one_ne_zero (a.symm.trans hg0)

private lemma countOpen : Set.Countable {H : Subgroup G | IsOpen (H : Set G)} := by
  have ct : Countable Qbar :=
    Cardinal.mk_le_aleph0_iff.mp
      (by simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qbar)
  apply (Set.countable_range (fun x : Qbar => ℚ⟮x⟯.fixingSubgroup)).mono
  intro H ho; let J : ClosedSubgroup G := ⟨H, (⟨H, ho⟩ : OpenSubgroup G).isClosed⟩
  let L := fixedField H
  have e : L.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField J
  have dim : FiniteDimensional ℚ L := (InfiniteGalois.isOpen_iff_finite L).mp (e ▸ ho)
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ L
  have topMap : IntermediateField.map L.val ⊤ = L := by
    ext w
    change (∃ z : L, z ∈ (⊤ : IntermediateField ℚ L) ∧ z.val = w) ↔ w ∈ L
    exact ⟨fun ⟨z, _, hz⟩ => hz ▸ z.2, fun hw => ⟨⟨w, hw⟩, trivial, rfl⟩⟩
  have eq : ℚ⟮x.val⟯ = L := by
    have h := congrArg (IntermediateField.map L.val) hx
    simpa [adjoin_map, topMap] using h
  exact ⟨x.val, (congrArg IntermediateField.fixingSubgroup eq).trans e⟩

/--
**Dense normal subgroups of binary-power index in the rational absolute Galois group.**
For each positive integer $n$ there is a dense nonopen normal subgroup of index $2^n$. The
signs on the square roots of the primes and of minus one can be specified simultaneously.
There are uncountably many index-two subgroups but only countably many open ones.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10, Proposition 7.29 and Remark 7.30, p. 103. Milne uses the full product of quadratic sign coordinates; the explicit family of distinct kernels is derived here.
-/
public theorem rational_absolute_galois_dense_binary_quotients :
    let E := AlgebraicClosure ℚ
    let G := Gal(E/ℚ)
    let I := Option Nat.Primes
    letI _rationalBinarySignTopology : TopologicalSpace (ZMod 2) := ⊥
    ∃ (r : I → E) (π : G →* Multiplicative (I → ZMod 2)),
      (∀ i, r i ^ 2 = (i.elim (-1 : ℚ) (fun p => (p.val : ℚ)) : E)) ∧
        Function.Surjective π ∧ Continuous π ∧
          (∀ σ i, σ (r i) = if (π σ).toAdd i = 0 then r i else -r i) ∧
            (∀ n : ℕ,
                0 < n →
                  ∃ f : G →* Multiplicative (Fin n → ZMod 2),
                    Function.Surjective f ∧
                      f.ker.index = 2 ^ n ∧
                        Dense (f.ker : Set G) ∧ ¬IsOpen (f.ker : Set G)) ∧
              (∃ H : (ℕ → Bool) ↪ Subgroup G,
                  ∀ b,
                    (H b).index = 2 ∧
                      (H b).Normal ∧ Dense (H b : Set G) ∧ ¬IsOpen (H b : Set G)) ∧
                Set.Countable {H : Subgroup G | H.index = 2 ∧ IsOpen (H : Set G)} := by
  classical
  intro E G I
  refine ⟨rt, signMap, ?_, signOnto, signCont, ?_, ?_, ?_, countOpen.mono (fun _ h => h.2)⟩
  · intro i; cases i <;> exact sq _
  · intro g i; change g (rt i) = if bit g i = 0 then _ else _
    rcases alternatives g i with h | h <;> simp [bit, h, neg_ne_self.mpr (rn i)]
  · intro n hn; let f := (nMap n).toMultiplicative.comp signMap
    have sur : Surjective f := (nOnto n).comp signOnto
    have non : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have den := signDense (nMap n) (fun w h => funext fun i => finiteVanish w h _)
    refine ⟨f, sur, ?_, den, notOpen f sur den⟩; rw [idx _ sur]
    change Nat.card (Fin n → ZMod 2) = _; simp
  · refine ⟨⟨_, branchInj⟩, fun b => ?_⟩; let f := branchChar b; have sur := branchOnto b
    have den := signDense (along (path b)) (fun w h => finiteVanish w h _)
    exact
      ⟨(idx f sur).trans (by change Nat.card (ZMod 2) = 2; simp),
        show f.ker.Normal from inferInstance, den, notOpen f sur den⟩


end
end IntermediateField
