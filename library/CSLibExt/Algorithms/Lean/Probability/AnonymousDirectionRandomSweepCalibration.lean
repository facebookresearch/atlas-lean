/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Direction aliases in a noisy adjacent-swap pass -/

@[expose] public section
namespace SweepMean

/-- **Continuation lengths retain all independent-swap products in the indicated direction.**
The list has one more entry than the edge-rate list. Its last entry is zero. The
first value is the expected number of rightward steps available if the tag has
reached the first edge before its clock.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies random choices. The
directional continuation curve is local. Defined here. -/
def spans : List ℚ → List ℚ
  | [] => [0] | p::r => let s:=spans r; p*(1+s.headD 0)::s

/-- **A feasible continuance curve has one local probability constraint per edge.**
The argument is the curve in the order of the sweep. Its entries omit the final
zero. A rightward crossing load can range from zero to one plus the next load.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives probabilistic
computation. The continuation feasibility predicate is local. Defined here. -/
def fits : List ℚ → Prop
  | [] => True | x::r => 0≤x ∧ x≤1+r.headD 0 ∧ fits r

/-- **The direction-specific edge probabilities are reconstructed by adjacent load ratios.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies random steps. The
recovering map is local. Defined here. -/
def rates : List ℚ → List ℚ
  | [] => [] | x::r => (x/(1+r.headD 0))::rates r

/-- **Expected tag displacements are the discrete differences of the edge crossing loads.**
For tag $i$, the preceding edge may send it back one slot; otherwise it can ride
the whole remaining sweep. Edge loads are listed in physical left-to-right order,
regardless of sweep direction. Thus loads are observable as cumulative sums of
mean changes in the positions of the original tags, with zero exterior loads.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives random computations. The
mean-displacement coordinates are local. Defined here. -/
def drift (last : ℚ) : List ℚ → List ℚ
  | [] => [-last] | x::r => (x-last)::drift x r

/-- **Two slope tests give all rational hidden-direction fits; a rightward displacement
of at least two slots can distinguish directions when adjacent positive loads occur.**
For a sweep whose edge decisions are independent, give just the expected final
position of each named tag. Nonnegative loads that rise and fall by at most one
towards the corresponding exterior zero can fit either direction; one-sided
slope bounds suffice for a specified direction. Its full probability vector is
then unique. If adjacent positive loads occur, some tag has positive probability
of travelling two or more slots to the right in a forward fit. A backward sweep
cannot send it that far right. Without such an adjacent pair, the two inferred
rate vectors coincide and neither pass has any two-step run.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies random choices. The
sweep direction and rate inverse is local. Proved here. -/
theorem calibration (L : List ℚ) :
    let admiss := fun p : List ℚ => ∀ u ∈ p,0≤u ∧ u≤1
    let forward := fun p : List ℚ => drift 0 (spans p).dropLast
    let backward := fun p : List ℚ => drift 0 (spans p.reverse).dropLast.reverse
    let jump : ℚ → List ℚ → Prop := fun prev p => ∃ i : Nat,
      0<(1-(prev::p)[i]?.getD 0)*(p[i]?.getD 0)*(p[i+1]?.getD 0)
    (∀ p,admiss p → ((forward p=drift 0 L) ↔ fits L ∧ p=rates L)) ∧
      (∀ p,admiss p → ((backward p=drift 0 L) ↔ fits L.reverse ∧ p=(rates L.reverse).reverse)) ∧
      (fits L ↔ ∃ p,admiss p ∧ forward p=drift 0 L) ∧
      (fits L.reverse ↔ ∃ p,admiss p ∧ backward p=drift 0 L) ∧
      ((fits L ∧ fits L.reverse) →
        (jump 0 (rates L) ∨ (rates L=L ∧ rates L.reverse=L.reverse ∧ ¬jump 0 (rates L)))) := by
  intro admiss forward backward jump
  have append p : spans p=(spans p).dropLast++[0] := by induction p with
    | nil => rfl | cons x xs ih => simp only [spans]; generalize ht : spans xs=t at *; cases t with
      | nil => simp at ih
      | cons a t => simp [List.dropLast_cons_of_ne_nil] at *; grind
  have head (x : List ℚ) : (x++[0]).headD 0=x.headD 0 := by cases x <;> rfl
  have inj r a b : drift r a=drift r b → a=b := by
    induction a generalizing r b with
    | nil => cases b with | nil => simp | cons x xs => cases xs <;> simp [drift]
    | cons x xs ih => cases b with
      | nil => cases xs <;> simp [drift]
      | cons y ys => intro eq; obtain ⟨h,t⟩ := List.cons.inj eq; have xy : x=y := by linarith
                     subst y; exact congrArg (x::·) (ih x ys t)
  have recover L p : admiss p → (spans p=L++[0] ↔ fits L ∧ p=rates L) := by
    induction p generalizing L with
    | nil => intro ok; cases L <;> simp [spans,fits,rates]
    | cons x xs ih =>
      intro ok; have good := ok _ (List.mem_cons_self ..)
      have tail : admiss xs := fun _ m => ok _ (.tail _ m)
      cases L with
      | nil => rw [spans,append xs]; simp [fits,rates]
      | cons a A =>
        have pos (f : fits A) : 0<1+A.headD 0 := by
          cases A with
          | nil => norm_num [List.headD]
          | cons h t => exact add_pos_of_pos_of_nonneg zero_lt_one f.1
        simp only [spans,List.cons_append,List.cons.injEq,rates,fits]
        constructor
        · rintro ⟨eq,h⟩; have g := (ih _ tail).1 h; rw [h,head] at eq
          have pp := pos g.1; refine ⟨⟨by nlinarith [mul_nonneg good.1 pp.le],by
            nlinarith [mul_nonneg (sub_nonneg.mpr good.2) pp.le],g.1⟩,(eq_div_iff pp.ne').2 eq,g.2⟩
        · rintro ⟨⟨lo,hi,f⟩,a1,pr⟩; have eq := (ih _ tail).2 ⟨f,pr⟩
          rw [eq,head,a1,div_mul_cancel₀ _ (pos f).ne']; exact ⟨rfl,rfl⟩
  have fwd p L (ok : admiss p) : forward p=drift 0 L ↔ fits L ∧ p=rates L := by
    rw [←recover _ _ ok]; constructor
    · intro e; rw [append]; exact congrArg (·++[0]) (inj 0 _ _ e)
    · intro e; dsimp [forward]; rw [e]; simp
  have ratioOk (A : List ℚ) (fit : fits A) : admiss (rates A) := by
    induction A with
    | nil => simp [rates,admiss]
    | cons a A ih =>
      obtain ⟨l,u,t⟩ := fit
      have pos : 0<1+A.headD 0 := by cases A with
        | nil => norm_num [List.headD]
        | cons b B => exact add_pos_of_pos_of_nonneg zero_lt_one t.1
      intro v m; rcases List.mem_cons.mp m with rfl|m
      · exact ⟨div_nonneg l pos.le,(div_le_one pos).2 u⟩
      · exact ih t _ m
  have bwd (p : List ℚ) (ok : admiss p) : backward p=drift 0 L ↔
      fits L.reverse ∧ p=(rates L.reverse).reverse := by
    have rev : admiss p.reverse := fun a ha => ok a (List.mem_reverse.mp ha)
    have eq : p=(rates L.reverse).reverse ↔ p.reverse=rates L.reverse := by
      rw [←List.reverse_inj (xs:=p)]; simp
    rw [eq,←fwd _ _ rev]; constructor
    · intro e; have h := inj 0 _ _ e
      exact congrArg (drift 0) (by simpa using congrArg List.reverse h)
    · intro e; have h := inj 0 _ _ e
      exact congrArg (drift 0) (by simpa using congrArg List.reverse h)
  refine ⟨fun p ok => fwd p L ok,bwd,?_,?_,?_⟩
  · constructor
    · intro ok; exact ⟨_,ratioOk L ok,(fwd _ _ (ratioOk L ok)).2 ⟨ok,rfl⟩⟩
    · rintro ⟨p,ok,eq⟩; exact ((fwd _ _ ok).1 eq).1
  · constructor
    · intro ok; have r := ratioOk _ ok
      have g : admiss (rates L.reverse).reverse := fun a ha => r a (List.mem_reverse.mp ha)
      exact ⟨_,g,(bwd _ g).2 ⟨ok,rfl⟩⟩
    · rintro ⟨p,ok,eq⟩; exact ((bwd _ ok).1 eq).1
  · rintro ⟨ok,_⟩; by_cases hit : jump 0 (rates L); · exact Or.inl hit
    let iso := fun (p : List ℚ) => p.IsChain (fun a b => a=0 ∨ b=0)
    have isol (p : List ℚ) (prev : ℚ) (ok : admiss p) (pr : prev<1 ∨ p.headD 0=0)
        (no : ¬jump prev p) : iso p := by
      induction p generalizing prev with
      | nil => exact List.isChain_nil
      | cons a A ih =>
        cases A with
        | nil => exact List.isChain_singleton _
        | cons b B =>
          have aa := ok a (by simp); have bb := ok b (by simp)
          have alt : a=0 ∨ b=0 := by
            by_contra! both; apply no; refine ⟨0,?_⟩
            have h : prev<1 := pr.resolve_right (by simpa using both.1)
            exact mul_pos (mul_pos (sub_pos.mpr h) (lt_of_le_of_ne aa.1 both.1.symm))
              (lt_of_le_of_ne bb.1 both.2.symm)
          apply List.isChain_cons_cons.mpr; refine ⟨alt,ih a (fun z m => ok z (.tail _ m)) ?_ ?_⟩
          · rcases alt with e|e; · left; rw [e]; decide
            exact Or.inr e
          · rintro ⟨i,h⟩; exact no ⟨i+1,h⟩
    have isolated := isol _ 0 (ratioOk L ok) (Or.inl (by decide)) hit
    have same (p : List ℚ) (h : iso p) : spans p=p++[0] := by
      induction p with
      | nil => rfl
      | cons a A ih =>
        have t := ih h.tail; rw [spans,t,head]; cases A with
        | nil => simp
        | cons b B => rcases (List.isChain_cons_cons.mp h).1 with eq|eq <;> simp [eq]
    have calibrated := (recover L (rates L) (ratioOk L ok)).2 ⟨ok,rfl⟩
    rw [same _ isolated] at calibrated; have out : rates L=L := by simpa using calibrated
    rw [out] at isolated
    have back : iso L.reverse := List.isChain_reverse.mpr (isolated.imp (fun {_ _} h => h.symm))
    have fixed A (h : iso A) : rates A=A := by
      induction A with
      | nil => rfl
      | cons a A ih =>
        rw [rates,ih h.tail]; cases A with
        | nil => simp
        | cons b B => rcases (List.isChain_cons_cons.mp h).1 with eq|eq <;> simp [eq]
    exact Or.inr ⟨out,fixed _ back,hit⟩

end SweepMean
