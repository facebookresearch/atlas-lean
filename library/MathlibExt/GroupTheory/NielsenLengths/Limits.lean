/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.NielsenLengths.Model

/-!
# Simultaneous limits of normalized lengths

Take a common ultrafilter refining the filter at infinity. Cap squared
displacements at sixteen before taking limits so that the resulting cost
is bounded on the entire five-generator automorphism group. This does not
change the lengths of any word of at most four moves.
-/

@[expose] public noncomputable section

namespace MathlibExt.NielsenLengths.Sequence

private theorem move_bound {α E : Type} [Fintype α] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : Displacement (MulAut (FreeGroup α)) E} (h : Normalized d)
    (w : List ((α × Bool) × (α × Bool))) :
    ‖d.vec (evaluate w)‖ ≤ w.length := by
  induction w with
  | nil => simp [evaluate]
  | cons a w ih =>
    rw [show evaluate (a :: w) = move a.1 a.2 * evaluate w from rfl, d.mul, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_comm (w.length : ℝ)]
    refine (norm_add_le _ _).trans (add_le_add (h.move_le _ _) ?_)
    rwa [LinearIsometryEquiv.norm_map]

private def capped (s : Sequence) (g : MulAut (FreeGroup (Fin 5))) (n : ℕ) : ℝ :=
  letI := s.finite n
  min 16 (‖(s.d n).vec (extend (first n) g)‖ ^ 2)

private theorem short (s : Sequence) (w : Odd.Word) (hw : w.length ≤ 4) (n : ℕ) :
    letI := s.finite n
    capped s (evaluate w) n = ‖s.vec n (first n) w‖ ^ 2 := by
  let := s.finite n
  apply min_eq_right
  rw [extend_evaluate]
  have lim : (w.length : ℝ) ≤ 4 := by exact_mod_cast hw
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (move_bound (s.norm n) _) 2) ?_
  rw [List.length_map]
  nlinarith [Nat.cast_nonneg (α := ℝ) w.length]

private theorem capped_inv (s : Sequence) (g : MulAut (FreeGroup (Fin 5))) (n : ℕ) :
    s.capped g⁻¹ n = s.capped g n := by
  let := s.finite n
  let u := extend (first n) g
  have eq : extend (first n) g⁻¹ = u⁻¹ := MulEquiv.ext fun _ => rfl
  have e := congrArg (fun v => ‖v‖) ((s.d n).inverse u)
  rw [LinearIsometryEquiv.norm_map, norm_neg] at e
  unfold capped
  rw [eq, e]

private theorem capped_double (s : Sequence) (g h : MulAut (FreeGroup (Fin 5))) (d : Double g h)
    (n : ℕ) : s.capped g n = s.capped h n := by
  let := s.finite n
  obtain ⟨p,q,hp,hq,eq⟩ := d.extend_along (first n)
  have e := congrArg (s.d n).vec eq
  rw [(s.d n).mul, (s.d n).mul, (s.norm n).fixed _ hp, (s.norm n).fixed _ hq,
    map_zero, zero_add, add_zero] at e
  unfold capped
  rw [← e, LinearIsometryEquiv.norm_map]

private theorem capped_limit (s : Sequence) (l : Ultrafilter ℕ)
    (g : MulAut (FreeGroup (Fin 5))) :
    ∃ x ∈ Set.Icc (0 : ℝ) 16, Filter.Tendsto (s.capped g) l (nhds x) := by
  have inside : Set.Icc (0 : ℝ) 16 ∈ l.map (s.capped g) := by
    rw [Ultrafilter.mem_map]
    apply Filter.Eventually.of_forall
    intro n
    let := s.finite n
    exact ⟨le_min (by norm_num) (sq_nonneg _), min_le_left _ _⟩
  obtain ⟨x,hx,h⟩ := isCompact_Icc.ultrafilter_le_nhds' _ inside
  rw [Ultrafilter.coe_map] at h
  exact ⟨x,hx,h⟩

/-- Any sequence of normalized displacements admits simultaneous limits
for words of length at most four on a nontrivial filter tending to infinity.
The cost function on all five-generator automorphisms is invariant under
inversion and signed changes of basis on both sides, has absolute value at
most sixteen, vanishes on the empty word and is one on the initial move. -/
theorem extract (s : Sequence) :
    ∃ (l : Filter ℕ) (D : Cost), Limits s l D ∧ Odd.Invariant D ∧
      (∀ g, |D g| ≤ 16) ∧ cost D [] = 0 ∧ cost D [initial] = 1 := by
  let u := Ultrafilter.of (Filter.atTop : Filter ℕ)
  choose D mem tend using s.capped_limit u
  have lim : Limits s u D := by
    refine ⟨inferInstance, Ultrafilter.of_le _, fun w hw => ?_⟩
    exact (tend (evaluate w)).congr' (Filter.Eventually.of_forall (s.short w hw))
  refine ⟨u, D, lim, ⟨?_,?_⟩, ?_, ?_, ?_⟩
  · intro g
    exact tendsto_nhds_unique ((tend g⁻¹).congr'
      (Filter.Eventually.of_forall (s.capped_inv g))) (tend g)
  · intro g h d
    exact tendsto_nhds_unique ((tend g).congr'
      (Filter.Eventually.of_forall (s.capped_double g h d))) (tend h)
  · intro g
    rw [abs_of_nonneg (mem g).1]
    exact (mem g).2
  · refine tendsto_nhds_unique (lim.tend [] (by decide)) ?_
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => ?_)
    let := s.finite n
    simp only [vec, extend_evaluate]
    simp [evaluate]
  · refine tendsto_nhds_unique (lim.tend [initial] (by decide)) ?_
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => ?_)
    let := s.finite n
    simp only [vec, extend_evaluate]
    simp only [initial, List.map_singleton, evaluate,
      List.prod_singleton]
    rw [(s.norm n).unit (first n 0,true) (first n 1,true)
      (fun e => (by decide : (0 : Fin 5) ≠ 1) ((first n).injective e))]
    norm_num

end MathlibExt.NielsenLengths.Sequence
