/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CongruentNumber
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# The eight signed points giving the same congruent-number triangle

## References

* Keith Conrad, *The congruent number problem*, Example 4.7 and Tables 3–4.
-/

namespace WeierstrassCurve.Affine
local notation "E" n => WeierstrassCurve.toAffine (congruentNumberCurve (n : ℚ))
private abbrev triple := ℚ × ℚ × ℚ
private def sides (n x y : ℚ) : triple := ((x^2-n^2)/y,2*n*x/y,(x^2+n^2)/y)
private def tri (n : ℚ) : Point (E n) → triple
  | .zero => 0
  | .some x y _ => sides n x y
private def variants (p : triple) : List triple :=
  let (a,b,c) := p
  [(a,b,c),(-a,-b,c),(-b,-a,-c),(b,a,-c),(-a,-b,-c),(a,b,-c),(b,a,c),(-b,-a,c)]
private def same (p q : triple) := |q.2.2|=|p.2.2| ∧
  ((|q.1|=|p.1| ∧ |q.2.1|=|p.2.1|) ∨ (|q.1|=|p.2.1| ∧ |q.2.1|=|p.1|))
private lemma sides_area {n x y : ℚ} (eq : y ^ 2 = x ^ 3 - n ^ 2 * x) (hy : y ≠ 0) :
    (sides n x y).1*(sides n x y).2.1=2*n := by dsimp [sides]; field_simp; linear_combination -n*eq
private lemma triangle_iff {n : ℚ} (hn : n ≠ 0) (p q : triple)
    (hp : p.1 * p.2.1 = 2 * n) (hq : q.1 * q.2.1 = 2 * n) : same p q ↔ q ∈ variants p := by
  rcases p with ⟨a,b,c⟩; rcases q with ⟨u,v,w⟩
  simp only [same,variants,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,abs_eq_abs] at *
  constructor
  · rintro ⟨hw,hu⟩
    rcases hu with ⟨hu,hv⟩|⟨hu,hv⟩ <;> rcases hu with hu|hu <;> rcases hv with hv|hv <;>
      rcases hw with hw|hw <;> subst u <;> subst v <;> subst w <;> simp_all <;> grind
  · rintro (h|h|h|h|h|h|h|h) <;> obtain ⟨hu,hv,hw⟩ := h <;>
      subst u <;> subst v <;> subst w <;> simp
private lemma tri_inj {n : ℚ} (hn : n ≠ 0) {P Q : Point (E n)}
    (h : tri n P = tri n Q) (hprod : (tri n P).1 * (tri n P).2.1 ≠ 0) : P = Q := by
  cases P with
  | zero => exact False.elim (hprod (by simp [tri]))
  | some x y hP =>
    cases Q with
    | zero => rw [h] at hprod; exact False.elim (hprod (by simp [tri]))
    | some u v hQ =>
      have hy : y≠0 := by rintro rfl; simp [tri,sides] at hprod
      have hv : v≠0 := by rintro rfl; rw [h] at hprod; simp [tri,sides] at hprod
      have ha := congrArg Prod.fst h
      have hb := congrArg (fun p : triple => p.2.1) h
      have hc := congrArg (fun p : triple => p.2.2) h
      change (sides n x y).1=(sides n u v).1 at ha
      change (sides n x y).2.2=(sides n u v).2.2 at hc
      have inv (x y : ℚ) (hy : y≠0) :
          (sides n x y).2.2-(sides n x y).1=2*n^2/y := by dsimp [sides]; ring
      have Y : y=v := by
        have eq : 2*n^2/y=2*n^2/v := by rw [←inv x y hy,←inv u v hv,ha,hc]
        field_simp at eq; grind
      subst v; have X : x=u := by change 2*n*x/y=2*n*u/y at hb; field_simp at hb; grind
      subst u; rfl

private lemma torsion_points (n : ℚ) (hn : n ≠ 0) (a : ℚ) (h : a = 0 ∨ a = n ∨ a = -n) :
    (E n).Nonsingular a 0 := by
  rw [nonsingular_iff,congruentNumberCurve_equation_iff]
  rcases h with rfl|rfl|rfl <;> simp [congruentNumberCurve] <;> grind

private def translations (n : ℚ) (hn : n ≠ 0) (P : Point (E n)) :=
  let p₀ := P+Point.some 0 0 (torsion_points n hn 0 (Or.inl rfl))
  let p₁ := P+Point.some n 0 (torsion_points n hn n (Or.inr (Or.inl rfl)))
  let p₂ := P+Point.some (-n) 0 (torsion_points n hn _ (Or.inr (Or.inr rfl)))
  [P,p₀,p₁,p₂,-P,-p₀,-p₁,-p₂]

private lemma translate_table {n x y : ℚ} (hn : n ≠ 0) (hy : y ≠ 0) (h : (E n).Nonsingular x y) :
    (translations n hn (.some x y h)).map (tri n)=variants (sides n x y) := by
  have eq := (congruentNumberCurve_equation_iff n x y).mp h.1
  have xx : x≠0 := by rintro rfl; simp [hy] at eq
  have xp : x≠n := by rintro rfl; apply hy; nlinarith [eq]
  have xm : x≠ -n := by rintro rfl; apply hy; nlinarith [eq]
  have neg (P : Point (E n)) : tri n (-P)=(-(tri n P).1,-(tri n P).2.1,-(tri n P).2.2) := by
    cases P with
    | zero => change (0:triple)=_; simp [tri]; rfl
    | some X Y H => rw [Point.neg_some]; dsimp [tri,sides,negY,congruentNumberCurve]; simp [div_neg]
  let P : Point (E n) := .some x y h
  have add (a : ℚ) (ha : (E n).Nonsingular a 0) (ne : x≠a) (u v : ℚ)
      (hu : (y/(x-a))^2-x-a=u) (hv : -(y/(x-a)*(u-x)+y)=v) :
      tri n (P+Point.some a 0 ha)=sides n u v := by
    dsimp [P]; rw [Point.add_of_X_ne ne]; dsimp only [tri]
    simp only [addY,negY,negAddY,addX,slope_of_X_ne ne,sub_zero,
      congruentNumberCurve,zero_mul,add_zero]
    rw [hu]; congr 1
  have A := add 0 (torsion_points n hn _ (Or.inl rfl)) xx (-n^2/x) (n^2*y/x^2)
    (by simp only [sub_zero]; field_simp; ring_nf; rw [eq]; ring)
    (by field_simp; ring)
  have B := add n (torsion_points n hn _ (Or.inr (Or.inl rfl))) xp
    (n*(x+n)/(x-n)) (-2*n^2*y/(x-n)^2)
    (by field_simp [sub_ne_zero.mpr xp]; ring_nf; rw [eq]; ring)
    (by field_simp [sub_ne_zero.mpr xp]; ring)
  have D := add (-n) (torsion_points n hn _ (Or.inr (Or.inr rfl))) xm
    (-n*(x-n)/(x+n)) (-2*n^2*y/(x+n)^2)
    (by field_simp [sub_neg_eq_add,show x+n≠0 by grind]; ring_nf; rw [eq]; ring)
    (by field_simp [sub_neg_eq_add,show x+n≠0 by grind]; ring)
  change (translations n hn P).map _=_
  simp only [translations,List.map_cons,List.map_nil,neg,A,B,D]
  dsimp [P,variants,tri,sides]; simp only [List.cons.injEq,Prod.mk.injEq]
  have xn := sub_ne_zero.mpr xp; have xn' := sub_ne_zero.mpr xm
  simp only [sub_neg_eq_add] at xn'
  repeat' constructor
  all_goals field_simp [xn,xn',hn,hy,xx]
  all_goals ring

/-- **Eight signed rational points yield exactly one unordered positive right triangle.**
For a rational congruent-number parameter $n>0$, translating an affine point off the axis
by the four rational two-torsion points, with both overall signs, gives eight distinct points.
These are exactly the points producing the same absolute side lengths up to interchanging the legs.


Source: Keith Conrad, [*The congruent number problem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf), Example 4.7, Tables 3–4, pp. 7–9. The exact fiber formulation is derived here. -/
public theorem congruent_triangle_eightfold_torsion_orbit {n x y : ℚ} (hn : 0 < n) (hy : y ≠ 0)
    (h : (congruentNumberCurve n).toAffine.Nonsingular x y) :
    let legs := fun X Y : ℚ => ((X^2-n^2)/Y,2*n*X/Y,(X^2+n^2)/Y)
    let read : Point (E n) → ℚ × ℚ × ℚ := fun q => match q with
      | .zero => 0
      | .some X Y _ => legs X Y
    let p := Point.some x y h
    ∃ (T₀ Tp Tm : Point (E n)) (h₀ : (E n).Nonsingular 0 0) (hp : (E n).Nonsingular n 0)
      (hm : (E n).Nonsingular (-n) 0), T₀=.some 0 0 h₀ ∧ Tp=.some n 0 hp ∧ Tm=.some (-n) 0 hm ∧
      let L := [p,p+T₀,p+Tp,p+Tm,-p,-(p+T₀),-(p+Tp),-(p+Tm)]
      let (a,b,c) := legs x y
      L.map read=[(a,b,c),(-a,-b,c),(-b,-a,-c),(b,a,-c),(-a,-b,-c),(a,b,-c),(b,a,c),(-b,-a,c)] ∧
        L.Nodup ∧ ∀ Q : Point (E n), Q∈L ↔ |(read Q).2.2|=|c| ∧
          ((|(read Q).1|=|a| ∧ |(read Q).2.1|=|b|) ∨ (|(read Q).1|=|b| ∧ |(read Q).2.1|=|a|)) := by
  let t₀ := torsion_points n hn.ne' 0 (Or.inl rfl)
  let tp := torsion_points n hn.ne' n (Or.inr (Or.inl rfl))
  let tm := torsion_points n hn.ne' (-n) (Or.inr (Or.inr rfl))
  refine ⟨_,_,_,t₀,tp,tm,rfl,rfl,rfl,?_⟩
  let p := Point.some x y h; let L := translations n hn.ne' p; let S := sides n x y
  have table : L.map (tri n)=variants S := translate_table hn.ne' hy h
  have eq := (congruentNumberCurve_equation_iff n x y).mp h.1
  have ar := sides_area eq hy
  have both : S.1^2+S.2.1^2=S.2.2^2 := by dsimp [S,sides]; ring
  have na : S.1≠0 := by dsimp [S]; intro e; rw [e,zero_mul] at ar; linarith
  have nb : S.2.1≠0 := by dsimp [S]; intro e; rw [e,mul_zero] at ar; linarith
  have nc : S.2.2≠0 := by
    intro e; rw [e] at both; nlinarith [sq_nonneg S.1,sq_nonneg S.2.1,sq_pos_of_ne_zero na]
  have diff : S.1≠S.2.1 ∧ S.1≠ -S.2.1 := by
    have ns : ¬IsSquare (2:ℚ) := (Rat.isSquare_natCast_iff (n := 2)).not.mpr (by norm_num)
    constructor <;> intro e <;> apply ns <;> use S.2.2/S.1 <;> field_simp <;>
      rw [e] at both ⊢ <;> nlinarith only [both]
  have distinct (s : triple) (ha : s.1≠0) (hb : s.2.1≠0) (hc : s.2.2≠0)
      (h : s.1≠s.2.1 ∧ s.1≠ -s.2.1) : (variants s).Nodup := by
    rcases s with ⟨a,b,c⟩; dsimp only at ha hb hc h
    have a1 : a ≠ -a := by intro e; apply ha; linarith
    have b1 : b ≠ -b := by intro e; apply hb; linarith
    have c1 : c ≠ -c := by intro e; apply hc; linarith
    have ab := h.1; have ab' := h.2
    have ba' : b ≠ -a := by intro e; apply ab'; linarith
    simp [variants,List.nodup_cons,Prod.mk.injEq,ab,ab.symm,ab',ab'.symm,ba',ba'.symm,
      a1,a1.symm,b1,b1.symm,c1,c1.symm]
  have nd := distinct S na nb nc diff
  refine ⟨table,List.Nodup.of_map _ (table ▸ nd),?_⟩
  intro Q; change Q∈L ↔ same S (tri n Q); constructor
  · intro m; have T : tri n Q ∈ L.map (tri n) := List.mem_map.mpr ⟨Q,m,rfl⟩; rw [table] at T
    have any (s q : triple) (h : q∈variants s) : same s q := by
      rcases s with ⟨a,b,c⟩; simp only [variants,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [same]
    exact any _ _ T
  · intro m; have nleg : (tri n Q).1≠0 := by rcases m.2 with m|m <;> grind [abs_eq_zero]
    have area : (tri n Q).1*(tri n Q).2.1=2*n := by
      cases Q with
      | zero => exact (nleg rfl).elim
      | some u v H =>
        apply sides_area ((congruentNumberCurve_equation_iff n u v).mp H.1)
        rintro rfl; simp [tri,sides] at nleg
    obtain ⟨q,hq,hv⟩ := List.mem_map.mp (show tri n Q ∈ L.map (tri n) by
      rw [table]; exact (triangle_iff hn.ne' S (tri n Q) ar area).mp m)
    exact tri_inj hn.ne' hv (by rw [hv,area]; positivity) ▸ hq

end WeierstrassCurve.Affine
