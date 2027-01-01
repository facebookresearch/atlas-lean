/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.NielsenLengths.Model
import MathlibExt.GroupTheory.NielsenLengths.Relabel
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Consequences of convergence on short words

Separate the vanishing correlations and star equations from the
positivity of the kernel on triples.
-/

public section

namespace MathlibExt.NielsenLengths.Sequence

noncomputable section

variable {α E : Type} [DecidableEq α] [Fintype α] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {d : Displacement (MulAut (FreeGroup α)) E}

/- A list of letters can have repetitions in both orientations. Match one
representative per index, then recover the other orientations. -/
private def relation (x y : α × Bool) : Option Bool :=
  if x.1 = y.1 then some (decide (x.2 = y.2)) else none

omit [Fintype α] in
private theorem realize [Finite α] {I : Type} (x y : I → α × Bool)
    (same : ∀ i j, relation (x i) (x j) = relation (y i) (y j)) :
    ∃ (g : MulAut (FreeGroup α)) (p : α → α × Bool), Signed g ∧
      Function.Injective (fun i => (p i).1) ∧ (∀ z, g (letter z) = letter (relabel p z)) ∧
      ∀ i, relabel p (x i) = y i := by
  let f := fun i => (x i).1
  let r : Set.range f → I := fun j => j.property.choose
  have rep (j : Set.range f) : (x (r j)).1 = j.val := j.property.choose_spec
  have inj : Function.Injective fun j => (x (r j)).1 :=
    fun i j e => Subtype.ext ((rep i).symm.trans (e.trans (rep j)))
  have inj' : Function.Injective fun j => (y (r j)).1 := by
    intro i j e
    apply inj
    have h := same (r i) (r j)
    simp only [relation, e, ite_true] at h
    split at h
    · assumption
    · contradiction
  obtain ⟨g,p,hg,hp,act,h⟩ := match_letters (x ∘ r) (y ∘ r) inj inj'
  refine ⟨g,p,hg,hp,act,fun i => ?_⟩
  let j := Set.rangeFactorization f i
  have ex : (x (r j)).1 = (x i).1 := rep j
  have s := same (r j) i
  simp only [relation, ex, ite_true] at s
  have e : relabel p (x (r j)) = y (r j) := h j
  split at s
  · rename_i ey
    have es := Option.some.inj s
    generalize x (r j) = a, x i = b, y (r j) = c, y i = t at ex ey es e ⊢
    rcases a with ⟨a,u⟩
    rcases b with ⟨b,v⟩
    rcases c with ⟨c,w⟩
    rcases t with ⟨t,z⟩
    simp only at ex ey
    subst b t
    simp only [relabel] at e ⊢
    generalize p a = q at e ⊢
    rcases q with ⟨k,t⟩
    cases u <;> cases v <;> cases w <;> cases z <;> simp_all
  · contradiction

private abbrev Triple := Label × Label × Label × ℕ

private def pick {X : Type} (a b c : X) (i : Fin 5) :=
  if i = 0 then a else if i = 1 then b else c

private def assign (n : ℕ) (x : Triple) (i : Fin 5) : Fin (n + 10) × Bool :=
  let t := pick x.1 x.2.1 x.2.2.1 i
  (⟨(3 * t.1 + i.val) % (n + 10), Nat.mod_lt _ (by omega)⟩, t.2)

private def pattern (x y : Triple) :=
  Alignments.number (overlap x.1 y.1) (overlap x.2.1 y.2.1) (overlap x.2.2.1 y.2.2.1)

private def other (n m : ℕ) (i : Fin 5) : Fin (n + 10) × Bool :=
  if m = 0 then (second n i,true) else
    (first n (Alignments.place m i).1, (Alignments.place m i).2)

private def slot (n m : ℕ) (a : Bool × Fin 3) : Fin (n + 10) × Bool :=
  let i := a.2.castLE (by decide : 3 ≤ 5)
  if a.1 then (first n i,true) else other n m i

private def chart (a b c : Option Bool) (u v : Bool × Fin 3) : Option Bool :=
  if u.2 = v.2 then
    if u.1 = v.1 then some true else pick a b c (u.2.castLE (by decide : 3 ≤ 5))
  else none

set_option maxHeartbeats 2000000 in
-- Check all 27 patterns on ordered pairs of the six slots.
private theorem slot_table : ∀ (a b c : Option Bool) (u v : Bool × Fin 3),
    relation (slot 0 (Alignments.number a b c) u) (slot 0 (Alignments.number a b c) v) =
      chart a b c u v := by decide +kernel

private theorem slot_eq (n : ℕ) (a b c : Option Bool) (u v : Bool × Fin 3) :
    relation (slot n (Alignments.number a b c) u) (slot n (Alignments.number a b c) v) =
      chart a b c u v := by
  rw [← slot_table]
  simp only [relation, Fin.ext_iff, slot, other, first, second]
  split_ifs <;> first | rfl | contradiction

private def actual (n : ℕ) (x y : Triple) (u : Bool × Fin 3) :=
  assign n (if u.1 then x else y) (u.2.castLE (by decide : 3 ≤ 5))

private theorem actual_eq (x y : Triple) (u v : Bool × Fin 3) :
    ∀ᶠ n in Filter.atTop, relation (actual n x y u) (actual n x y v) =
      chart (overlap x.1 y.1) (overlap x.2.1 y.2.1) (overlap x.2.2.1 y.2.2.1) u v := by
  let t (u : Bool × Fin 3) :=
    let z := if u.1 then x else y
    pick z.1 z.2.1 z.2.2.1 (u.2.castLE (by decide : 3 ≤ 5))
  filter_upwards [Filter.eventually_ge_atTop (3 * (t u).1 + 3 * (t v).1)] with n hn
  have hu : 3 * (t u).1 + u.2.val < n + 10 := by omega
  have hv : 3 * (t v).1 + v.2.val < n + 10 := by omega
  have eq : 3 * (t u).1 + u.2.val = 3 * (t v).1 + v.2.val ↔
      u.2 = v.2 ∧ (t u).1 = (t v).1 := by omega
  unfold relation
  simp only [Fin.ext_iff]
  change (if (3 * (t u).1 + u.2.val) % (n + 10) = (3 * (t v).1 + v.2.val) % (n + 10)
    then some (decide ((t u).2 = (t v).2)) else none) = _
  simp only [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv, eq]
  clear eq hu hv hn
  rcases u with ⟨b,i⟩
  rcases v with ⟨c,j⟩
  by_cases h : i = j
  · subst j
    cases b <;> cases c <;> simp only [t, chart, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, true_and, decide_true] <;>
      unfold pick <;> split_ifs <;> simp [overlap, eq_comm] <;> grind
  · simp [chart, h]

private def image (f : Fin 5 → α × Bool) (a : Fin 5 × Bool) :=
  if a.2 then f a.1 else ((f a.1).1, !(f a.1).2)

private def spell (f : Fin 5 → α × Bool) (w : Odd.Word) :=
  evaluate (w.map fun (x,y) => (image f x, image f y))

omit [Fintype α] in
private theorem plain (e : Fin 5 ↪ α) (w : Odd.Word) :
    spell (fun i => (e i,true)) w = extend e (evaluate w) := by
  rw [extend_evaluate]
  have h (a : Fin 5 × Bool) : image (fun i => (e i,true)) a = (e a.1,a.2) := by
    cases a with | mk i b => cases b <;> rfl
  simp only [spell, h]

private theorem small (x : ℕ) :
    (Odd.baseWord x).length ≤ 2 ∧ ∀ a ∈ Odd.baseWord x, a.1.1.val < 3 ∧ a.2.1.val < 3 := by
  constructor
  · simp only [Odd.baseWord, List.length_map, Odd.decode]
    split_ifs <;> simp
  · intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private theorem change_letters (h : Normalized d) (g : MulAut (FreeGroup α)) (p : α → α × Bool)
    (hg : Signed g) (inj : Function.Injective fun i => (p i).1)
    (act : ∀ z, g (letter z) = letter (relabel p z)) (f k : Fin 5 → α × Bool)
    (eq : ∀ i : Fin 5, i.val < 3 → relabel p (f i) = k i) (x : ℕ) :
    d.act g (d.vec (spell f (Odd.baseWord x))) = d.vec (spell k (Odd.baseWord x)) := by
  have e (a : Fin 5 × Bool) (ha : a.1.val < 3) : relabel p (image f a) = image k a := by
    unfold image
    rw [← eq _ ha]
    cases a with
    | mk i s =>
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, relabel]
        cases (f i).2 <;> simp_all [relabel]
      · rfl
  have commute (w : Odd.Word) (hw : ∀ a ∈ w, a.1.1.val < 3 ∧ a.2.1.val < 3) :
      g * spell f w = spell k w * g := by
    induction w with
    | nil => simp [spell, evaluate]
    | cons a w ih =>
      have ha := hw a List.mem_cons_self
      change g * (move (image f a.1) (image f a.2) * spell f w) =
        move (image k a.1) (image k a.2) * spell k w * g
      rw [← mul_assoc, transport g p inj act, e _ ha.1, e _ ha.2, mul_assoc,
        ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)), mul_assoc]
  have hv := congrArg d.vec (commute _ (small x).2)
  rwa [d.mul, d.mul, h.fixed g hg, map_zero, add_zero, zero_add] at hv

variable {s : Sequence} {l : Filter ℕ} {D : Cost}

private def point (s : Sequence) (n : ℕ) (x : Triple) : EuclideanSpace ℝ (s.Ω n) :=
  letI := s.finite n
  (s.d n).vec (spell (assign n x) (Odd.baseWord x.2.2.2))

private theorem joint (s : Sequence) (x y : Triple) :
    ∀ᶠ n in Filter.atTop, letI := s.finite n
      ∃ f : EuclideanSpace ℝ (s.Ω n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (s.Ω n),
        f (s.vec n (first n) (Odd.baseWord x.2.2.2)) = point s n x ∧
        f ((s.d n).vec (spell (other n (pattern x y)) (Odd.baseWord y.2.2.2))) = point s n y := by
  filter_upwards [Filter.eventually_all.mpr fun u =>
    Filter.eventually_all.mpr fun v => actual_eq x y u v] with n h
  let := s.finite n
  obtain ⟨g,p,hg,hp,act,e⟩ := realize (slot n (pattern x y)) (actual n x y)
    (fun u v => (slot_eq n _ _ _ u v).trans (h u v).symm)
  refine ⟨(s.d n).act g, ?_, ?_⟩
  · rw [vec, ← plain]
    exact change_letters (s.norm n) g p hg hp act _ (assign n x)
      (fun i hi => e (true,⟨i.val,hi⟩)) _
  · exact change_letters (s.norm n) g p hg hp act _ (assign n y)
      (fun i hi => e (false,⟨i.val,hi⟩)) _

private theorem point_limit (h : Limits s l D) (x : Triple) :
    Filter.Tendsto (fun n => letI := s.finite n; ‖point s n x‖ ^ 2)
      l (nhds (cost D (Odd.baseWord x.2.2.2))) := by
  refine (h.tend _ ((small _).1.trans (by decide))).congr' ?_
  filter_upwards [(joint s x x).filter_mono h.top] with n hx
  let := s.finite n
  obtain ⟨f,hf,_⟩ := hx
  simp only [← hf, LinearIsometryEquiv.norm_map]

private theorem polar {G : Type} [Group G] (δ : Displacement G E) (a b : G) :
    ‖δ.vec (a⁻¹ * b)‖ ^ 2 =
      ‖δ.vec a‖ ^ 2 + ‖δ.vec b‖ ^ 2 - 2 * inner ℝ (δ.vec a) (δ.vec b) := by
  have e : δ.act a (δ.vec (a⁻¹ * b)) = δ.vec b - δ.vec a := by
    rw [eq_sub_iff_add_eq', ← δ.mul, mul_inv_cancel_left]
  rw [← (δ.act a).norm_map, e, norm_sub_sq_real, real_inner_comm]
  ring

private theorem aligned (n m : ℕ) (hm : m ≠ 0) (u v : Odd.Word) :
    extend (first n) (evaluate (Alignments.backwards u ++
        v.map fun (a,b) => (Alignments.placed m a, Alignments.placed m b))) =
      (extend (first n) (evaluate u))⁻¹ * spell (other n m) v := by
  have aux (w z : Odd.Word) :
      extend (first n) (evaluate (w ++ z)) =
        extend (first n) (evaluate w) * extend (first n) (evaluate z) := by
    simp only [extend_evaluate]
    simp only [evaluate, List.map_append, List.prod_append]
  have inv (g : MulAut (FreeGroup (Fin 5))) :
      extend (first n) g⁻¹ = (extend (first n) g)⁻¹ := MulEquiv.ext fun _ => rfl
  have e (a : Fin 5 × Bool) : (first n (Alignments.placed m a).1, (Alignments.placed m a).2) =
      image (other n m) a := by
    simp only [Alignments.placed, image, other, ite_eq_right hm]
    cases a.2 <;> cases (Alignments.place m a.1).2 <;> rfl
  rw [aux, Alignments.evaluate_backwards, inv]
  congr 1
  simp only [extend_evaluate, List.map_map, Function.comp_def, e, spell]

private theorem gram_limit (h : Limits s l D) (ha : Apart s l) (x y : Triple) :
    Filter.Tendsto (fun n => letI := s.finite n; 2 * inner ℝ (point s n x) (point s n y))
      l (nhds (triples (Alignments.family D) (x,y))) := by
  let u := Odd.baseWord x.2.2.2
  let v := Odd.baseWord y.2.2.2
  let xy := (x.2.2.2, y.2.2.2)
  change Filter.Tendsto _ _ (nhds (if pattern x y = 0 then 0 else
    cost D u + cost D v - cost D (Alignments.word xy (pattern x y + 1))))
  split
  · rename_i hz
    have lim := (ha x.2.2.2 y.2.2.2).const_mul 2
    rw [mul_zero] at lim
    refine lim.congr' ?_
    filter_upwards [(joint s x y).filter_mono h.top] with n hn
    let := s.finite n
    obtain ⟨f,hx,hy⟩ := hn
    rw [hz, show other n 0 = fun i => (second n i,true) from rfl, plain] at hy
    rw [← hx, ← hy, LinearIsometryEquiv.inner_map_map]
    rfl
  · rename_i hp
    have word : Alignments.word xy (pattern x y + 1) =
        Alignments.backwards u ++ v.map fun (a,b) =>
          (Alignments.placed (pattern x y) a, Alignments.placed (pattern x y) b) := by
      generalize pattern x y = m at *
      cases m
      · contradiction
      · rfl
    have short : (Alignments.word xy (pattern x y + 1)).length ≤ 4 := by
      simp only [word, Alignments.backwards, List.length_append, List.length_map,
        List.length_reverse]
      exact Nat.add_le_add (small _).1 (small _).1
    refine (((point_limit h x).add (point_limit h y)).sub (h.tend _ short)).congr' ?_
    filter_upwards [(joint s x y).filter_mono h.top] with n hn
    let := s.finite n
    obtain ⟨f,hx,hy⟩ := hn
    simp only [word, ← hx, ← hy, vec, aligned n _ hp, polar, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.inner_map_map]
    ring

/-- Apply `Matrix.posSemidef_gram` with integer weights indexed by the
positions in the list and double its quadratic form. -/
private theorem gram_nonneg {X : Type} (v : X → E) (t : List (ℤ × X)) :
    0 ≤ (t.map fun a => (t.map fun b =>
      (a.1 : ℝ) * b.1 * (2 * inner ℝ (v a.2) (v b.2))).sum).sum := by
  have pos := (Matrix.posSemidef_gram ℝ (fun i => v (t.get i).2)).dotProduct_mulVec_nonneg
    (fun i => (t.get i).1)
  rw [← List.ofFn_get t]
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, Matrix.mulVec, dotProduct,
    Pi.star_apply, star_trivial, Matrix.gram_apply, Finset.mul_sum, mul_assoc, mul_comm,
    mul_left_comm] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) pos

/-- For a sequence of normalized displacements with short word limits along
a nontrivial filter tending to infinity, if disjoint base triples have
vanishing inner products in the limit, the kernel on signed triples is
symmetric and nonnegative on every finite integer combination. -/
theorem form_of_apart :
  ∀ {s : Sequence} {l : Filter ℕ} {D : Cost}, Limits s l D → Apart s l →
    Form (triples (Alignments.family D)) := by
  intro s l D h ha
  let := h.ne
  constructor
  · intro x y
    refine tendsto_nhds_unique (gram_limit h ha x y) ((gram_limit h ha y x).congr' ?_)
    apply Filter.Eventually.of_forall
    intro n
    let := s.finite n
    exact congrArg (fun r : ℝ => 2 * r) (real_inner_comm _ _)
  · intro t
    have lim := tendsto_list_sum t (fun a _ => tendsto_list_sum t fun b _ =>
      (gram_limit h ha a.2 b.2).const_mul ((a.1 : ℝ) * b.1))
    apply ge_of_tendsto lim
    apply Filter.Eventually.of_forall
    intro n
    let := s.finite n
    exact gram_nonneg (point s n) t

/- The same scalar occurs at every leaf outside the two labels of the
initial move and the center. Cauchy–Schwarz and the star estimate force
that scalar to vanish in the limit. -/
private def single (e : Fin 5 ↪ α) (a : Step) := move (e a.1.1,a.1.2) (e a.2.1,a.2.2)

private def corr (s : Sequence) (i : Fin 5) (n : ℕ) : ℝ :=
  letI := s.finite n
  inner ℝ ((s.d n).vec (single (first n) initial))
    (Normalized.edge (s.d n) (first n i) (first n 2))

private theorem star_bound (s : Sequence) (i : Fin 5) (hi : i ≠ 2) (n : ℕ) :
    |corr s i n| ≤ Real.sqrt (64 / ((n : ℝ) + 1)) := by
  let := s.finite n
  let e := first n
  let u := s.d n
  let v := u.vec (single e initial)
  let fresh : Fin (n + 1) ↪ Fin (n + 10) :=
    ⟨fun j => ⟨j.val + 5, by omega⟩, by intro a b h; apply Fin.ext; simpa using congrArg Fin.val h⟩
  let t := Finset.univ.map fresh
  have size : t.card = n + 1 := by simp [t]
  have eq : inner ℝ v (∑ j ∈ t, Normalized.edge u (e i) j) = (n + 1 : ℝ) * corr s i n := by
    have leaf (j) (hj : j ∈ t) : inner ℝ v (Normalized.edge u (e i) j) = corr s i n := by
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
      let σ := Equiv.swap (e 2) (fresh k)
      have fix (z : Fin 5) (hz : z ≠ 2) : σ (e z) = e z := by
        apply Equiv.swap_apply_of_ne_of_ne (e.injective.ne hz)
        intro h
        have bad : z.val = k.val + 5 := congrArg Fin.val h
        omega
      obtain ⟨f,m,a⟩ := (s.norm n).permute σ
      symm
      change inner ℝ (u.vec (move (e 0,true) (e 1,true))) (Normalized.edge u (e i) (e 2)) = _
      rw [← f.inner_map_map, m, a, fix 0 (by decide), fix 1 (by decide), fix i hi,
        Equiv.swap_apply_left]
      rfl
    rw [inner_sum, Finset.sum_congr rfl leaf, Finset.sum_const, size, nsmul_eq_mul, Nat.cast_succ]
  have hv : ‖v‖ = 1 := (s.norm n).unit _ _ (e.injective.ne (by decide : (0 : Fin 5) ≠ 1))
  have bound := abs_real_inner_le_norm v (∑ j ∈ t, Normalized.edge u (e i) j)
  rw [eq, hv, one_mul] at bound
  have sq := (pow_le_pow_left₀ (abs_nonneg _) bound 2).trans ((s.norm n).star (e i) t)
  rw [size, Nat.cast_succ, sq_abs, mul_pow] at sq
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n : ℝ) + 1)
  linarith

private theorem corr_limit (s : Sequence) (i : Fin 5) (hi : i ≠ 2) :
    Filter.Tendsto (corr s i) Filter.atTop (nhds 0) := by
  have lim : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop := by
    exact Filter.tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have z := (lim.const_div_atTop 64).sqrt
  rw [Real.sqrt_zero] at z
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero (fun _ => abs_nonneg _) (star_bound s i hi) z)

private def rate (s : Sequence) (n : ℕ) := |corr s 3 n / 8|

private def error (s : Sequence) (n : ℕ) := Real.sqrt (4 * rate s n)

private theorem decay (s : Sequence) :
    Filter.Tendsto (rate s) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (error s) Filter.atTop (nhds 0) := by
  have r : Filter.Tendsto (rate s) Filter.atTop (nhds 0) := by
    unfold rate
    simpa only [zero_div, abs_zero] using
      ((corr_limit s 3 (by decide)).div_const 8).abs
  exact ⟨r, by unfold error; simpa only [mul_zero, Real.sqrt_zero] using (r.const_mul 4).sqrt⟩

variable {G : Type} [Group G] {δ : Displacement G E} {a b c : G} {z t : ℝ}

/- Record both errors. The translation error adds under products and
controls the extra inner product introduced by the cocycle law. -/
private structure Estimate (δ : Displacement G E) (a b : G) (z t : ℝ) : Prop where
  commute : Commute a b
  prod : |inner ℝ (δ.vec a) (δ.vec b)| ≤ z
  diff : ‖δ.vec b - δ.act a (δ.vec b)‖ ≤ t

private theorem Estimate.flip (h : Estimate δ a b z t) : Estimate δ b a z t := by
  refine ⟨h.commute.symm, by rw [real_inner_comm]; exact h.prod, ?_⟩
  have e : δ.vec a - δ.act b (δ.vec a) = δ.vec b - δ.act a (δ.vec b) := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [← δ.mul, ← δ.mul, h.commute.eq]
  rw [e]
  exact h.diff

private theorem Estimate.pair (h : Estimate δ a c z t) (k : Estimate δ b c z t)
    (hb : ‖δ.vec b‖ ≤ 1) : Estimate δ (a*b) c (z+z+t) (t+t) := by
  refine ⟨h.commute.mul_left k.commute, ?_, ?_⟩
  · have aux := abs_real_inner_le_norm (δ.act a (δ.vec b)) (δ.vec c - δ.act a (δ.vec c))
    rw [LinearIsometryEquiv.norm_map, inner_sub_right, LinearIsometryEquiv.inner_map_map] at aux
    have bound := aux.trans (mul_le_mul hb h.diff (norm_nonneg _) zero_le_one)
    rw [one_mul] at bound
    rw [δ.mul, inner_add_left]
    exact abs_le.mpr (by constructor <;>
      linarith [(abs_le.mp h.prod).1, (abs_le.mp h.prod).2, (abs_le.mp k.prod).1,
        (abs_le.mp k.prod).2, (abs_le.mp bound).1, (abs_le.mp bound).2])
  · rw [δ.act_mul, ← sub_add_sub_cancel (δ.vec c) (δ.act a (δ.vec c)), ← map_sub]
    refine (norm_add_le _ _).trans (add_le_add h.diff ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact k.diff

private theorem separate (s : Sequence) (n : ℕ) (x y u v : Fin (n + 10) × Bool)
    (h : x.1 ≠ u.1) (i : x.1 ≠ v.1) (j : y.1 ≠ u.1) (k : y.1 ≠ v.1) :
    letI := s.finite n
    Estimate (s.d n) (move x y) (move u v) (rate s n) (error s n) := by
  let := s.finite n
  have rt : 0 ≤ rate s n := abs_nonneg _
  have et : 0 ≤ error s n := Real.sqrt_nonneg _
  by_cases xy : x.1 = y.1
  · rw [move_same _ _ xy]
    exact ⟨Commute.one_left _, by simpa, by simpa⟩
  by_cases uv : u.1 = v.1
  · rw [move_same _ _ uv]
    exact ⟨Commute.one_right _, by simpa, by simpa⟩
  have four : Four x.1 y.1 u.1 v.1 := ⟨xy,h,i,j,k,uv⟩
  let e := first n
  have ref : Four (e 0) (e 1) (e 3) (e 2) := by
    unfold Four
    repeat' first | constructor | apply e.injective.ne; decide
  have prod : |inner ℝ ((s.d n).vec (move x y)) ((s.d n).vec (move u v))| ≤ rate s n := by
    have eq := (s.norm n).disjoint_edge (e 0,true) (e 1,true) (e 3,true) (e 2,true) ref
    rw [(s.norm n).disjoint_eq _ _ _ _ x y u v ref four] at eq
    change _ ≤ |inner ℝ ((s.d n).vec (move (e 0,true) (e 1,true)))
      (Normalized.edge (s.d n) (e 3) (e 2)) / 8|
    rw [eq, mul_div_cancel_left₀ _ (by norm_num)]
  refine ⟨commute_moves _ _ _ _ four, prod, Real.le_sqrt_of_sq_le ?_⟩
  rw [(s.norm n).disjoint_defect _ _ _ _ four]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans prod) (by norm_num)

private def low (a : Step) := a.1.1.val < 3 ∧ a.2.1.val < 3

omit [Fintype α] in
private theorem two (e : Fin 5 ↪ α) (x : ℕ) :
    ∃ a b : Step, low a ∧ low b ∧
      extend e (evaluate (Odd.baseWord x)) = single e a * single e b := by
  have h := small x
  rw [extend_evaluate]
  let z : Step := ((0,true),(0,true))
  have hz : low z := by unfold low; decide
  have ez : single e z = 1 := move_same _ _ rfl
  generalize Odd.baseWord x = w at *
  match w with
  | [] => exact ⟨z,z,hz,hz,by simp [ez, evaluate]⟩
  | [a] =>
    exact ⟨a,z,h.2 _ (by simp),hz,by simp [single, evaluate, z, move_same]⟩
  | [a,b] =>
    exact ⟨a,b,h.2 _ (by simp),h.2 _ (by simp),by simp [single, evaluate]⟩
  | a :: b :: c :: w => simp at h

private theorem apart (s : Sequence) (l : Filter ℕ) (hl : l ≤ Filter.atTop) : Apart s l := by
  intro x y
  obtain ⟨r,t⟩ := decay s
  have j := (r.add r).add t
  have lim := (j.add j).add (t.add t)
  simp only [add_zero] at lim
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero (fun _ => abs_nonneg _) _ (lim.mono_left hl)
  intro n
  let := s.finite n
  have aux (a b : Step) (ha : low a) :
      Estimate (s.d n) (single (first n) a) (single (second n) b) (rate s n) (error s n) := by
    have sep (i j : Fin 5) (hi : i.val < 3) : first n i ≠ second n j := by
      intro h
      have eq : i.val = j.val + 3 := congrArg Fin.val h
      omega
    exact separate s n _ _ _ _ (sep _ _ ha.1) (sep _ _ ha.1) (sep _ _ ha.2) (sep _ _ ha.2)
  obtain ⟨a,b,ha,hb,hx⟩ := two (first n) x
  obtain ⟨c,d,_,_,hy⟩ := two (second n) y
  have pair (z : Step) :=
    ((aux a z ha).pair (aux b z hb) ((s.norm n).move_le _ _)).flip
  have bound := ((pair c).pair (pair d) ((s.norm n).move_le _ _)).flip.prod
  simp only [vec, hx, hy]
  exact bound

omit [Fintype α] in
private theorem singleton (e : Fin 5 ↪ α) (a : Step) :
    extend e (evaluate [a]) = single e a := by
  rw [extend_evaluate]
  simp [single, evaluate]

private theorem distance (s : Sequence) (n : ℕ) (a : Step) (ha : a.1.1 ≠ a.2.1) :
    letI := s.finite n
    2 * ‖s.vec n (first n) [initial]‖ ^ 2 -
        ‖s.vec n (first n) (Alignments.backwards [initial] ++ [a])‖ ^ 2 =
      2 * inner ℝ ((s.d n).vec (single (first n) initial)) ((s.d n).vec (single (first n) a)) := by
  let := s.finite n
  let e := first n
  have inv : extend e (evaluate (Alignments.backwards [initial] ++ [a])) =
      (single e initial)⁻¹ * single e a := by
    rw [extend_evaluate, show Alignments.backwards [initial] = [((0,true),(1,false))] from rfl]
    simp [evaluate, single, initial, move_inv]
  have unit (b : Step) (hb : b.1.1 ≠ b.2.1) : ‖(s.d n).vec (single e b)‖ = 1 :=
    (s.norm n).unit _ _ (e.injective.ne hb)
  rw [vec, vec, inv, singleton, polar, unit a ha, unit initial (by decide)]
  ring

private theorem star_zero (h : Limits s l D) (i : Fin 5) (hi : i = 0 ∨ i = 1) :
    starValue D i = 0 := by
  let := h.ne
  have ne : i ≠ 2 := by rcases hi with rfl | rfl <;> decide
  let w := fourSigns i 2 ++ fourSigns 2 i
  have lim := tendsto_list_sum w fun a _ =>
    ((h.tend [initial] (by decide)).const_mul 2).sub
      (h.tend (Alignments.backwards [initial] ++ [a]) (by simp [Alignments.backwards]))
  have other := ((corr_limit s i ne).mono_left h.top).const_mul 2
  rw [mul_zero] at other
  apply tendsto_nhds_unique lim
  refine other.congr' (Filter.Eventually.of_forall fun n => ?_)
  let := s.finite n
  let v := (s.d n).vec (single (first n) initial)
  let val := fun a : Step => 2 * inner ℝ v ((s.d n).vec (single (first n) a))
  have dir (j k : Fin 5) :
      ((fourSigns j k).map val).sum =
        2 * inner ℝ v (Normalized.directed (s.d n) (first n j) (first n k)) := by
    simp only [Normalized.directed, Fintype.sum_bool, inner_add_right, fourSigns, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, val, single]
    ring
  have sum : 2 * corr s i n = (w.map val).sum := by
    simp only [w, List.map_append, List.sum_append, dir, corr, Normalized.edge, inner_add_right,
      mul_add, v]
  refine sum.trans (congrArg List.sum (List.map_congr_left fun a ha => ?_))
  exact (distance s n a (by simp only [w, fourSigns, List.mem_append, List.mem_cons,
    List.not_mem_nil] at ha; grind)).symm

private theorem suffix_bound (h : Estimate δ a b z t) (w : G)
    (hw : ‖δ.vec w‖ ≤ 1) (ha : ‖δ.vec a‖ ≤ 1) :
    |‖δ.vec (w * (a * b))‖ ^ 2 - ‖δ.vec (w * a)‖ ^ 2 -
      ‖δ.vec (w * b)‖ ^ 2 + ‖δ.vec w‖ ^ 2| ≤ 2 * (z + t + t) := by
  let r := δ.vec b - δ.act a (δ.vec b)
  have bound (v : E) (hv : ‖v‖ ≤ 1) (x : E) (hx : ‖x‖ ≤ t) : |inner ℝ v x| ≤ t :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hv hx (norm_nonneg _) zero_le_one).trans
      (one_mul _).le)
  have eq : ‖δ.vec (w * (a * b))‖ ^ 2 - ‖δ.vec (w * a)‖ ^ 2 -
      ‖δ.vec (w * b)‖ ^ 2 + ‖δ.vec w‖ ^ 2 =
      2 * (inner ℝ (δ.vec a) (δ.vec b) - inner ℝ (δ.vec a) r -
        inner ℝ (δ.vec w) (δ.act w r)) := by
    simp only [δ.mul, norm_add_sq_real, LinearIsometryEquiv.norm_map, map_add,
      LinearIsometryEquiv.inner_map_map, inner_add_right,
      r, map_sub, inner_sub_right]
    ring
  rw [eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add h.prod (bound _ ha _ h.diff))) (bound _ hw _ ?_))
  rw [LinearIsometryEquiv.norm_map]
  exact h.diff

private theorem suffix_zero (h : Limits s l D) (w a b : Step)
    (sep : Four a.1.1 a.2.1 b.1.1 b.2.1) :
    cost D [w,a,b] - cost D [w,a] - cost D [w,b] + cost D [w] = 0 := by
  let := h.ne
  have lim := (((h.tend [w,a,b] (by simp)).sub (h.tend [w,a] (by simp))).sub
    (h.tend [w,b] (by simp))).add (h.tend [w] (by simp))
  obtain ⟨r,t⟩ := decay s
  have upper := ((r.add t).add t).const_mul 2
  simp only [add_zero, mul_zero] at upper
  refine tendsto_nhds_unique lim ((tendsto_zero_iff_abs_tendsto_zero _).mpr ?_)
  apply squeeze_zero (fun _ => abs_nonneg _) _ (upper.mono_left h.top)
  intro n
  let := s.finite n
  let e := first n
  obtain ⟨_,xu,xv,yu,yv,_⟩ := sep
  have est : Estimate (s.d n) (single e a) (single e b) (rate s n) (error s n) :=
    separate s n _ _ _ _ (e.injective.ne xu) (e.injective.ne xv) (e.injective.ne yu)
      (e.injective.ne yv)
  have bound := suffix_bound est (single e w) ((s.norm n).move_le _ _) ((s.norm n).move_le _ _)
  simp only [vec, extend_evaluate]
  simpa only [single, evaluate, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one] using bound

/-- For any sequence of normalized displacements and any short word limit
along a nontrivial filter tending to infinity, the inner products on disjoint
base triples tend to zero along that filter. The two star equations and
the disjoint suffix identity hold for the limiting costs. -/
theorem apart_and_equations :
  ∀ {s : Sequence} {l : Filter ℕ} {D : Cost}, Limits s l D → Apart s l ∧ Equations D := by
  intro s l D h
  exact ⟨apart s l h.top, star_zero h, suffix_zero h⟩

end

end MathlibExt.NielsenLengths.Sequence
