/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

/-!
# Prime and sign coordinates for rational multiquadratic extensions

## References

* J. S. Milne, *Fields and Galois Theory*, Example 5.31 and Remark 5.32.
-/
namespace IntermediateField
open Polynomial Module Complex
open scoped IntermediateField
noncomputable section
private abbrev V :=
  Option Nat.Primes

private def rad : V → ℚ
  | none => -1
  | some p => (p.val : ℚ)

private def rt (v : V) : ℂ :=
  v.elim I (fun p => ↑(Real.sqrt p.val))

private lemma nz (v : V) : rad v ≠ 0 := by
  cases v with
  | none => norm_num [rad]
  | some p => change (p.val : ℚ) ≠ 0; exact_mod_cast p.prop.ne_zero

private lemma sq (v : V) : rt v ^ 2 = (rad v : ℂ) := by
  cases v with
  | none => simp [rt, rad]
  | some p =>
    dsimp [rt, rad]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_cast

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
      · exact Finset.mem_insert_of_mem (h w ((toggle _ _ _ bn).mpr (by simpa [e] using hw)))

section Generic

variable {L : Type*} [Field L] [CharZero L]

private def has (F : IntermediateField ℚ L) (b : ℚ) :=
  ∃ w ∈ F, w ^ 2 = (b : L)

private lemma quadraticStep (F : IntermediateField ℚ L) (r : L) (d : ℚ) (hd : d ≠ 0)
    (hr : r ^ 2 = (d : L)) (out : ¬has F d) :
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
  have repr (w : E) : ∃ a c : F, (w : L) = a + c * r := by
    obtain ⟨g, deg, e⟩ := P.exists_eq_aeval w
    have dd : P.dim = 2 := P.finrank.symm.trans d2; rw [dd] at deg
    use g.coeff 0, g.coeff 1
    have exp :=
      eval₂_eq_sum_range' (p := g) (n := 2) (f := algebraMap F E) (x := P.gen) (by omega)
    rw [e, aeval_def, exp]; simp [Finset.sum_range_succ, P]
  refine ⟨d2, ?_⟩; intro b; constructor
  · rintro ⟨w, hw, h⟩; obtain ⟨a, c, e⟩ := repr ⟨w, hw⟩
    change w = (a : L) + c * r at e
    have ac : (a : L) = 0 ∨ (c : L) = 0 := by
      by_contra! np; apply no
      have n : 2 * (a : L) * c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) np.1) np.2
      have form :
        r =
          ((b : L) - (a : L) ^ 2 - (c : L) ^ 2 * (d : L)) /
            (2 * (a : L) * (c : L)) := by
        apply (eq_div_iff n).mpr; rw [e] at h
        linear_combination h - (c : L) ^ 2 * hr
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
  · have incl (v : L) (hv : v ∈ F) : v ∈ E := E.algebraMap_mem (⟨v, hv⟩ : F)
    rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩)
    · exact ⟨v, incl v hv, h⟩
    · exact
        ⟨v * r, E.mul_mem (incl v hv) (mem_adjoin_simple_self F r), by
          rw [mul_pow, h, hr]; push_cast; field_simp⟩

variable (r : V → L) (hr : ∀ v, r v ^ 2 = (rad v : L))

private abbrev fieldAt (S : Finset V) :=
  adjoin ℚ (r '' (S : Set V))

include hr in
private lemma rn (v : V) : r v ≠ 0 := by
  intro e; have h := hr v; rw [e] at h
  exact (nz v) (by exact_mod_cast (by simpa using h.symm : (rad v : L) = 0))

include hr in
private lemma classify (S : Finset V) :
    finrank ℚ (fieldAt r S) = 2 ^ S.card ∧ ∀ b : ℚ, b ≠ 0 → (has (fieldAt r S) b ↔ ok S b) := by
  induction S using Finset.induction_on with
  | empty =>
    have f : fieldAt r ∅ = ⊥ := by simp [fieldAt]
    rw [f]; refine ⟨by simp, ?_⟩; intro b bn
    have h : has (⊥ : IntermediateField ℚ L) b ↔ IsSquare b := by
      constructor
      · rintro ⟨w, ⟨a, rfl⟩, e⟩; change (a : L) ^ 2 = (b : L) at e
        exact
          ⟨a, by
            exact_mod_cast (by simpa only [pow_two] using e.symm : (b : L) = (a : L) * a)⟩
      · rintro ⟨a, e⟩
        exact
          ⟨a, ⟨a, rfl⟩, by
            exact_mod_cast (by simpa only [pow_two] using e.symm : a ^ 2 = b)⟩
    rw [h, Rat.isSquare_iff_even_factorization]; constructor
    · rintro ⟨pos, ev⟩ (w | w) hw
      · exact (pos.not_gt hw).elim
      · exact (hw (ev w.val w.prop)).elim
    · intro H
      refine
        ⟨le_of_not_gt (fun v => Finset.notMem_empty none (H none v)), fun p hp => ?_⟩
      by_contra odd
      exact Finset.notMem_empty (some (⟨p, hp⟩ : Nat.Primes)) (H (some ⟨p, hp⟩) odd)
  | @insert j S hj ih =>
    let F := fieldAt r S
    have o : ¬has F (rad j) := fun h => hj ((ih.2 _ (nz j)).mp h j ((badRad ..).mpr rfl))
    let E := F⟮r j⟯
    have eq : fieldAt r (insert j S) = E.restrictScalars ℚ := by
      rw [restrictScalars_adjoin_eq_sup]; change adjoin ℚ _ = adjoin ℚ _ ⊔ adjoin ℚ _
      rw [← adjoin_union]; congr 1; ext w; simp [Set.mem_image, Set.mem_insert_iff]
    obtain ⟨dim, rec⟩ := quadraticStep F (r j) (rad j) (nz j) (hr j) o
    rw [eq]
    refine
      ⟨?_, fun b bn =>
        (rec b).trans
          ((or_congr (ih.2 b bn) (ih.2 _ (div_ne_zero bn (nz j)))).trans
            (insertOK S j b bn).symm)⟩
    change finrank ℚ E = _
    have : Module.Free F E := Module.Free.of_divisionRing F E
    rw [← Module.finrank_mul_finrank ℚ F E, dim, show finrank ℚ F = 2 ^ S.card from ih.1,
      Finset.card_insert_of_notMem hj, pow_succ]

include hr in
private lemma normalEach (S : Finset V) : Normal ℚ (fieldAt r S) := by
  induction S using Finset.induction_on with
  | empty => rw [show fieldAt r ∅ = ⊥ by simp [fieldAt]]; infer_instance
  | @insert j S _
    ih =>
    have id : fieldAt r (insert j S) = fieldAt r S ⊔ ℚ⟮r j⟯ := by
      rw [fieldAt, fieldAt, ← adjoin_union]; congr 1; ext w; simp [Set.image_insert_eq]
    have sing : fieldAt r { j } = ℚ⟮r j⟯ := by simp [fieldAt]
    have dim := (classify r hr { j }).1; rw [sing, Finset.card_singleton, pow_one] at dim
    let quad : Algebra.IsQuadraticExtension ℚ ℚ⟮r j⟯ := ⟨dim⟩
    let ns : Normal ℚ ℚ⟮r j⟯ := inferInstance
    rw [id]; infer_instance

private abbrev root (S : Finset V) (i : S) : fieldAt r S :=
  ⟨r i, subset_adjoin ℚ _ ⟨i, i.prop, rfl⟩⟩

include hr in
private lemma uniq (S : Finset V) (e : S → Bool) :
    ∃! σ : fieldAt r S ≃ₐ[ℚ] fieldAt r S,
      ∀ j : S, σ (root r S j) = if e j then -(root r S j) else root r S j := by
  classical
  let K := fieldAt r S; let A := K ≃ₐ[ℚ] K
  let :=
    FiniteDimensional.of_finrank_pos (K := ℚ) (V := K)
      (by rw [show finrank ℚ K = _ from (classify r hr S).1]; positivity)
  let gal : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, normalEach r hr S⟩
  let signs (σ : A) (v : S) : Bool := decide (σ (root r S v) = -root r S v)
  have non (j : S) : root r S j ≠ 0 := fun eq => rn r hr j (congrArg Subtype.val eq)
  have table (σ : A) (v : S) :
      σ (root r S v) = if signs σ v then -root r S v else root r S v := by
    have rr : root r S v ^ 2 = algebraMap ℚ K (rad v) := Subtype.ext (hr _)
    have eq : σ (root r S v) ^ 2 = (root r S v) ^ 2 := by
      rw [← map_pow, rr, AlgEquiv.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with g | g <;> simp [signs, g]
  have inj : Function.Injective signs := by
    intro g h eq; apply AlgEquiv.coe_toAlgHom_injective; apply adjoin_algHom_ext
    rintro _ ⟨v, hv, rfl⟩; let i : S := ⟨v, hv⟩; change g (root r S i) = h (root r S i)
    rw [table g, table h, eq]
  have card : Nat.card A = Nat.card (S → Bool) := by
    rw [IsGalois.card_aut_eq_finrank, (classify r hr S).1]; simp
  let := Fintype.ofFinite A
  have onto :=
    ((Fintype.bijective_iff_injective_and_card signs).mpr
        ⟨inj, by simpa only [Fintype.card_eq_nat_card] using card⟩).2
  obtain ⟨g, hg⟩ := onto e; refine ⟨g, fun v => by rw [← hg]; exact table .., ?_⟩
  intro h hh; apply inj; rw [hg]; funext v; specialize hh v; cases he : e v
  · have pos : h (root r S v) = root r S v := by
      simpa only [he, Bool.false_eq_true, ite_false] using hh
    simp only [signs, pos, decide_eq_false_iff_not]
    exact Ne.symm (neg_ne_self.mpr (non v))
  · have neg : h (root r S v) = -root r S v := by simpa only [he, ite_true] using hh
    simp only [signs, neg, decide_true]

end Generic

/--
**Square roots of the primes and of $-1$ generate multiquadratic Galois extensions.**
Let $L$ be a field containing $\mathbb Q$. Index square roots by the primes and one extra index
$\infty$: let $r_p \in L$ satisfy $r_p^2 = p$ for each prime $p$, and let $r_\infty \in L$ satisfy
$r_\infty^2 = -1$. For a finite set $S$ of indices let $K = \mathbb Q(r_v : v \in S) \subseteq L$.
Then $K/\mathbb Q$ is Galois of degree $2^{|S|}$. A nonzero rational $b$ is a square in $K$
exactly when $b > 0$ or $\infty \in S$, and $v_p(b)$ is even for every prime $p \notin S$. For
every choice of signs $\varepsilon_v \in \{1, -1\}$, $v \in S$, there is exactly one automorphism
$\sigma$ of $K$ with $\sigma(r_v) = \varepsilon_v r_v$ for all $v \in S$, and it satisfies
$\sigma(\prod_{v \in T} r_v) / \prod_{v \in T} r_v = \prod_{v \in T} \varepsilon_v$ for every
$T \subseteq S$.
-/
public theorem rational_multiquadratic_support_pairing_of_sq {L : Type*} [Field L]
    [Algebra ℚ L] (r : Option Nat.Primes → L)
    (hr : ∀ v, r v ^ 2 = algebraMap ℚ L (v.elim (-1) fun p => (p.val : ℚ)))
    (S : Finset (Option Nat.Primes)) :
    let K := adjoin ℚ (r '' (S : Set (Option Nat.Primes)))
    let g (v : S) : K := ⟨r v, subset_adjoin ℚ _ ⟨v, v.prop, rfl⟩⟩
    IsGalois ℚ K ∧
      Module.finrank ℚ K = 2 ^ S.card ∧
        (∀ b : ℚˣ,
            IsSquare (algebraMap ℚ K (b : ℚ)) ↔
              (none ∉ S → 0 < (b : ℚ)) ∧
                ∀ p : Nat.Primes, some p ∉ S → Even (padicValRat p.val b)) ∧
          ∀ signs : S → Bool,
            ∃! σ : K ≃ₐ[ℚ] K,
              (∀ j : S, σ (g j) = if signs j then -g j else g j) ∧
                ∀ T : Finset S,
                  σ (∏ j ∈ T, g j) / (∏ j ∈ T, g j) =
                    ∏ j ∈ T, (if signs j then -1 else 1 : K) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  obtain rfl : ‹Algebra ℚ L› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hr' : ∀ v, r v ^ 2 = (rad v : L) := fun v => by cases v <;> exact hr _
  intro K g
  change
    IsGalois ℚ (fieldAt r S) ∧
      finrank ℚ (fieldAt r S) = 2 ^ S.card ∧
        (∀ b : ℚˣ, IsSquare (algebraMap ℚ (fieldAt r S) (b : ℚ)) ↔ _) ∧
          ∀ signs : S → Bool,
            ∃! σ : fieldAt r S ≃ₐ[ℚ] fieldAt r S,
              (∀ j : S, σ (root r S j) = if signs j then -root r S j else root r S j) ∧
                ∀ T : Finset S,
                  σ (∏ j ∈ T, root r S j) / (∏ j ∈ T, root r S j) =
                    ∏ j ∈ T, (if signs j then -1 else 1 : fieldAt r S)
  let normK := normalEach r hr' S
  let fin :=
    FiniteDimensional.of_finrank_pos (K := ℚ) (V := fieldAt r S)
      (by rw [(classify r hr' S).1]; positivity)
  refine ⟨isGalois_iff.mpr ⟨inferInstance, normK⟩, (classify r hr' S).1, ?_, ?_⟩
  · intro b
    have eq : IsSquare (algebraMap ℚ (fieldAt r S) (b : ℚ)) ↔ has (fieldAt r S) b := by
      constructor
      · rintro ⟨v, eq⟩
        exact ⟨v, v.prop, by simpa [pow_two] using congrArg Subtype.val eq.symm⟩
      · rintro ⟨v, hv, eq⟩
        exact
          ⟨⟨v, hv⟩,
            Subtype.ext
              (by change ((b : ℚ) : L) = v * v; simpa only [pow_two] using eq.symm)⟩
    rw [eq, (classify r hr' S).2 b b.ne_zero]; constructor
    · intro H
      exact
        ⟨fun hn => lt_of_le_of_ne (le_of_not_gt (fun h => hn (H none h))) b.ne_zero.symm,
          fun p hp => by_contra (fun h => hp (H (some p) h))⟩
    · rintro ⟨sg, pr⟩ (v | p) hv
      · by_contra h; exact (sg h).not_gt hv
      · by_contra h; exact hv (pr p h)
  · intro signs; obtain ⟨e, h, un⟩ := uniq r hr' S signs
    refine ⟨e, ⟨h, ?_⟩, fun v hv => un _ hv.1⟩
    intro T; rw [map_prod, ← Finset.prod_div_distrib]; apply Finset.prod_congr rfl
    intro j _; change e (root r S j) / root r S j = _; rw [h]
    have no : root r S j ≠ 0 := fun eq => rn r hr' j (congrArg Subtype.val eq)
    cases signs j <;> simp [no]

/--
**Prime support controls rational squares and all Kummer characters in
$\mathbb Q(\sqrt p : p\in S)$ and $\mathbb Q(i,\sqrt p : p\in S)$.**
For a finite set $S$ of primes, let $K=\mathbb Q(\sqrt p:p\in S)$, or $K=\mathbb Q(i,\sqrt p:p\in
S)$. Then $[K:\mathbb Q]=2^{|S|}$, respectively $2^{|S|+1}$. A rational unit becomes a square
exactly when its valuations are even off the chosen primes and its sign is positive unless i was
adjoined. Each assignment of signs is realized by a unique automorphism. On a squarefree product,
the Kummer pairing multiplies exactly the selected signs.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
v5.10, Theorem 5.30, Example 5.31(b) and Remark 5.32, pp. 75–76. -/
public theorem rational_multiquadratic_support_pairing (S : Finset (Option Nat.Primes)) :
    let r : Option Nat.Primes → ℂ := fun v =>
      v.elim Complex.I (fun p => ↑(Real.sqrt p.val))
    let K := adjoin ℚ (r '' (S : Set (Option Nat.Primes)))
    let g (v : S) : K := ⟨r v, subset_adjoin ℚ _ ⟨v, v.prop, rfl⟩⟩
    IsGalois ℚ K ∧
      Module.finrank ℚ K = 2 ^ S.card ∧
        (∀ b : ℚˣ,
            IsSquare (algebraMap ℚ K (b : ℚ)) ↔
              (none ∉ S → 0 < (b : ℚ)) ∧
                ∀ p : Nat.Primes, some p ∉ S → Even (padicValRat p.val b)) ∧
          ∀ signs : S → Bool,
            ∃! σ : K ≃ₐ[ℚ] K,
              (∀ j : S, σ (g j) = if signs j then -g j else g j) ∧
                ∀ T : Finset S,
                  σ (∏ j ∈ T, g j) / (∏ j ∈ T, g j) =
                    ∏ j ∈ T, (if signs j then -1 else 1 : K) := by
  intro r K g
  exact rational_multiquadratic_support_pairing_of_sq r
    (fun v => by rw [eq_ratCast]; cases v <;> exact sq _) S

end
end IntermediateField
