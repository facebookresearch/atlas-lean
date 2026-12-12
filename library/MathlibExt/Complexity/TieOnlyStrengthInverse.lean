/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Two rows of tie probabilities identify a tie weight and all relative strengths.**
In each model, for positive strength coordinates $u,v$ and a strictly positive tie
parameter $t$, use weights $u^2,v^2,tuv$ for the two winners and a tie, respectively.
Record only the tie probability. Two distinct, ordered anchor
strengths and a third label suffice: no order is required for the third label. If
comparisons involving either anchor agree, including the anchor pair but excluding
self-comparisons, only a common rescaling of all coordinates is possible, and the tie
weight itself is identified. No winning-side probabilities are used.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Example 8.2, p. 208, introduces a three-symbol probability space. The
inverse for three-outcome pair reports after retaining only the tie frequencies is proved here. -/
theorem tie_only_strength_inverse {I : Type*} (p q : I → ℝ) (t s : ℝ)
    (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i) (pt : 0 < t) (ps : 0 < s) (a b c : I)
    (ba : b ≠ a) (bc : b ≠ c) (ac : p a < p c) (AC : q a < q c) :
    let V := fun (p : I → ℝ) i j => p i/p j+p j/p i
    let tie := fun p (t : ℝ) i j => t/(t+V p i j)
    ((∀ i,i≠a → tie p t a i=tie q s a i) ∧ (∀ i,i≠c → tie p t c i=tie q s c i) ↔
      t=s ∧ ∃ k>0,∀ i,q i=k*p i) := by
  intro V tie
  have bound (u : I → ℝ) (pos : ∀ i,0<u i) i j : 2≤V u i j := by
    have form : V u i j=((u i)^2+(u j)^2)/(u i*u j) := by
      dsimp only [V]; field_simp [(pos i).ne',(pos j).ne']
    rw [form,le_div_iff₀ (mul_pos (pos i) (pos j))]; nlinarith only [sq_nonneg (u i-u j)]
  have id3 (u : I → ℝ) (pos : ∀ i,0<u i) :
      (V u a b)^2+(V u c b)^2+(V u a c)^2=4+V u a b*V u c b*V u a c := by
    dsimp only [V]; field_simp [(pos a).ne',(pos b).ne',(pos c).ne']; ring
  have forbid (x y z k : ℝ) (px : 2≤x) (py : 2≤y) (pz : 2≤z) (big : 1<k)
      (id : x^2+y^2+z^2=4+x*y*z)
      (scaled : (k*x)^2+(k*y)^2+(k*z)^2=4+(k*x)*(k*y)*(k*z)) : False := by
    have eq : (k-1)*(k^2*(x*y*z)-4*(k+1))=0 := by linear_combination k^2*id-scaled
    have prod : 8≤x*y*z := calc (8:ℝ) = 2*2*2 := by norm_num
                               _ ≤ x*y*z := by gcongr
    have rem := (mul_eq_zero.mp eq).resolve_left (sub_pos.mpr big).ne'
    nlinarith only [rem,mul_nonneg (sq_nonneg k) (sub_nonneg.mpr prod),
      mul_pos (show 0<2*k+1 by linarith only [big]) (sub_pos.mpr big)]
  let R := fun x : ℝ => x+1/x
  have vr (w : I → ℝ) (pos : ∀ i,0<w i) i j : V w i j=R (w j/w i) := by
    dsimp only [R,V]; field_simp [(pos i).ne',(pos j).ne']; ring
  have roots (x y : ℝ) (px : 0<x) (py : 0<y) (eq : R x=R y) : x=y ∨ x*y=1 := by
    dsimp only [R] at eq; field_simp [px.ne',py.ne'] at eq
    have f : (x-y)*(x*y-1)=0 := by linear_combination eq
    rcases mul_eq_zero.mp f with h|h <;> [left;right] <;> exact sub_eq_zero.mp h
  constructor
  · rintro ⟨left,right⟩
    have scale i j (h : tie p t i j=tie q s i j) : V q i j=s/t*V p i j := by
      have u := bound p pp i j; have v := bound q pq i j
      have eq := (div_eq_div_iff (by linarith only [pt,u] : t+V p i j≠0)
        (by linarith only [ps,v] : s+V q i j≠0)).mp h
      field_simp [pt.ne']; linear_combination eq
    have ca : c≠a := by rintro rfl; exact lt_irrefl _ ac
    have f := scale _ _ (left b ba); have g := scale _ _ (right b bc)
    have h := scale _ _ (left c ca)
    have rate : t=s := by
      rcases lt_trichotomy t s with lt|eq|lt
      · have id := id3 q pq; rw [f,g,h] at id
        exact False.elim (forbid _ _ _ _ (bound p pp a b) (bound p pp c b) (bound p pp a c)
          ((one_lt_div pt).mpr lt) (id3 p pp) id)
      · exact eq
      · have rev (x y : ℝ) (eq : x=s/t*y) : y=t/s*x := by rw [eq]; field_simp [ps.ne',pt.ne']
        have id := id3 p pp; rw [rev _ _ f,rev _ _ g,rev _ _ h] at id
        exact False.elim (forbid _ _ _ _ (bound q pq a b) (bound q pq c b) (bound q pq a c)
          ((one_lt_div ps).mpr lt) (id3 q pq) id)
    have rows d (sel : d=a ∨ d=c) i : V p d i=V q d i := by
      by_cases e : i=d
      · subst i; dsimp only [V]; rw [div_self (pp d).ne',div_self (pq d).ne']
      · have same : tie p t d i=tie q s d i := by
          rcases sel with rfl|rfl
          · exact left i e
          · exact right i e
        have z := scale d i same; rwa [←rate,div_self pt.ne',one_mul,eq_comm] at z
    let e := p c/p a; have pe : 1<e := (one_lt_div (pp a)).mpr ac
    have qe : q c/q a=e := by
      have z := rows a (Or.inl rfl) c; rw [vr _ pp,vr _ pq] at z
      have gt := (one_lt_div (pq a)).mpr AC
      rcases roots _ _ (div_pos (pp c) (pp a)) (div_pos (pq c) (pq a)) z with u|u
      · exact u.symm
      · change e*(q c/q a)=1 at u
        nlinarith only [mul_pos (sub_pos.mpr pe) (div_pos (pq c) (pq a)),gt,u]
    refine ⟨rate,q a/p a,div_pos (pq a) (pp a),fun i => ?_⟩
    let x := p i/p a; let y := q i/q a
    have px : 0<x := div_pos (pp i) (pp a); have py : 0<y := div_pos (pq i) (pq a)
    have ratio (w : I → ℝ) (pos : ∀ i,0<w i) : w i/w c=(w i/w a)/(w c/w a) := by
      field_simp [(pos a).ne',(pos c).ne']
    have z := rows a (Or.inl rfl) i; have w := rows c (Or.inr rfl) i
    rw [vr _ pp,vr _ pq] at z w; rw [ratio p pp,ratio q pq,qe] at w
    have same : x=y := by
      rcases roots x y px py z with u|u; · exact u
      have ep := zero_lt_one.trans pe
      rcases roots _ _ (div_pos px ep) (div_pos py ep) w with v|v
      · exact (div_left_inj₀ ep.ne').mp v
      · change x/e*(y/e)=1 at v; field_simp [ep.ne'] at v
        nlinarith only [v,u,mul_pos (sub_pos.mpr pe) (add_pos ep one_pos)]
    dsimp only [x,y] at same; field_simp [(pp a).ne',(pq a).ne'] at same ⊢
    linear_combination -same
  · rintro ⟨rfl,k,pk,eq⟩; have row i j : tie p t i j=tie q t i j := by
      dsimp only [tie,V]; rw [eq i,eq j,mul_div_mul_left _ _ pk.ne',mul_div_mul_left _ _ pk.ne']
    exact ⟨fun i _ => row _ i,fun i _ => row _ i⟩

end MathlibExt.Probability
