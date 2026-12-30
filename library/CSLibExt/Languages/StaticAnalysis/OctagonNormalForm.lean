/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.OctagonStrongClosure
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The normal form of an octagon

We compare the alternating algorithm with a pass of ordinary shortest-path updates followed
by a single tightening. For the latter, a minimum of three potentials gives a witness for
any finite lower estimate of an entry. This also handles entries equal to infinity.
-/

namespace Cslib.StaticAnalysis

variable {n : ℕ} {R : Type*}

local notation "Idx" => Fin n × Bool
local notation "Bounds" => Matrix Idx Idx (WithTop R)

/-! ### Ordinary pivots and the two signs of a variable -/

section Pivots

variable {ι : Type*}

-- Leave the diagonals alone until both pivots of a round have been processed.
private def pivot [Add R] [LinearOrder R] (m : Matrix ι ι (WithTop R)) (p : ι) :
    Matrix ι ι (WithTop R) := fun i j => min (m i j) (m i p + m p j)

private def Through [Add R] [LinearOrder R] (m : Matrix ι ι (WithTop R)) (k : ι) : Prop :=
  ∀ i j, m i j ≤ m i k + m k j

variable [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
  {m : Matrix ι ι (WithTop R)} {s : ι → R}

private lemma twoEdges (hs : s ∈ dbmDomain m) (i j k : ι) :
    (↑(s j - s i) : WithTop R) ≤ m i k + m k j := by
  have h := add_le_add (mem_dbmDomain.mp hs i k) (mem_dbmDomain.mp hs k j)
  rwa [← WithTop.coe_add, sub_add_sub_cancel'] at h

private lemma mem_pivot (hs : s ∈ dbmDomain m) (p : ι) : s ∈ dbmDomain (pivot m p) :=
  mem_dbmDomain.mpr fun i j => le_min (mem_dbmDomain.mp hs i j) (twoEdges hs i j p)

-- For an old pivot k, expand the two new edges through k. The term that visits p twice
-- contains the nonnegative circuit p → k → p and can be bounded by visiting p just once.
private lemma through_pivot (hs : s ∈ dbmDomain m) (p k : ι)
    (hk : k = p ∨ Through m k) : Through (pivot m p) k := by
  intro i j
  have direct : pivot m p i j ≤ m i j := min_le_left _ _
  have detour : pivot m p i j ≤ m i p + m p j := min_le_right _ _
  rcases hk with rfl | hk
  · have h : 0 ≤ m k k := by simpa using mem_dbmDomain.mp hs k k
    simpa only [pivot, min_eq_left (le_add_of_nonneg_right h),
      min_eq_left (le_add_of_nonneg_left h)] using detour
  have hcycle : 0 ≤ m p k + m k p := by simpa using twoEdges hs p p k
  simp only [pivot, min_add, add_min, le_min_iff]
  refine ⟨⟨direct.trans (hk i j), ?_⟩, ⟨?_, ?_⟩⟩
  · rw [add_assoc]
    exact detour.trans (add_le_add le_rfl (hk p j))
  · rw [← add_assoc]
    exact detour.trans (add_le_add (hk i p) le_rfl)
  · calc
      pivot m p i j ≤ m i p + m p j := detour
      _ ≤ m i p + (m p k + m k p) + m p j :=
        add_le_add (le_add_of_nonneg_right hcycle) le_rfl
      _ = _ := by simp only [add_assoc]

end Pivots

section Rounds

variable [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
  {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)} {s : Fin n × Bool → R}

-- The only extra walk in the two successive ordinary pivots repeats the first pivot.
private lemma paired_pivots (hs : s ∈ dbmDomain m) (k : Fin n) (i j : Idx) :
    octagonClosureStep k m i j = if i = j then 0 else
      pivot (pivot m (k, false)) (k, true) i j := by
  let p := (k, false)
  let q := (k, true)
  have h : 0 ≤ m p q + m q p := by simpa using twoEdges hs p p q
  have extra : m i p + m p j ≤ m i p + m p q + (m q p + m p j) := by
    simpa only [add_assoc] using add_le_add (le_add_of_nonneg_right (a := m i p) h)
      (le_refl (m p j))
  unfold octagonClosureStep
  split
  · rfl
  simp only [pivot, min_add, add_min]
  rw [← min_assoc (min _ _) _ (_ + _ + (_ + _)), ← min_assoc _ _ (_ + _ + (_ + _)),
    min_eq_left (((min_le_left _ _).trans (min_le_right _ _)).trans extra)]
  simp only [p, add_assoc, min_assoc, min_left_comm, min_comm]

private lemma mem_round (hs : s ∈ dbmDomain m) (k : Fin n) :
    s ∈ dbmDomain (octagonClosureStep k m) := by
  apply mem_dbmDomain.mpr
  intro i j
  rw [paired_pivots hs]
  split
  · subst j
    simp
  exact mem_dbmDomain.mp (mem_pivot (mem_pivot hs _) _) i j

private lemma through_round (hs : s ∈ dbmDomain m) (k : Fin n) (v : Idx)
    (hv : v.1 = k ∨ Through m v) : Through (octagonClosureStep k m) v := by
  have h : Through (pivot (pivot m (k, false)) (k, true)) v := by
    apply through_pivot (mem_pivot hs _)
    rcases v with ⟨u, b⟩
    rcases hv with rfl | hv
    · cases b
      · exact .inr (through_pivot hs _ _ (.inl rfl))
      · exact .inl rfl
    exact .inr (through_pivot hs _ _ (.inr hv))
  intro i j
  by_cases hi : i = v
  · subst i
    simp [octagonClosureStep]
  by_cases hj : v = j
  · subst j
    simp [octagonClosureStep]
  by_cases hij : i = j
  · subst j
    rw [paired_pivots hs, ite_eq_left rfl]
    simpa using twoEdges (mem_round hs k) i i v
  simpa only [paired_pivots hs, ite_eq_right hij, ite_eq_right hi, ite_eq_right hj] using h i j

omit [IsOrderedAddMonoid R] in
private lemma round_le (hs : s ∈ dbmDomain m) (k : Fin n) (i j : Idx) :
    octagonClosureStep k m i j ≤ m i j := by
  unfold octagonClosureStep
  split
  · subst j
    simpa using mem_dbmDomain.mp hs i i
  exact min_le_left _ _

private lemma round_mono {b : Bounds} (h : ∀ i j, b i j ≤ m i j) (k : Fin n) (i j : Idx) :
    octagonClosureStep k b i j ≤ octagonClosureStep k m i j := by
  unfold octagonClosureStep
  split
  · exact le_rfl
  exact min_le_min (h _ _) (min_le_min (add_le_add (h _ _) (h _ _))
    (min_le_min (add_le_add (h _ _) (h _ _)) (min_le_min
      (add_le_add (add_le_add (h _ _) (h _ _)) (h _ _))
      (add_le_add (add_le_add (h _ _) (h _ _)) (h _ _)))))

end Rounds

section Comparison

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)}

private lemma tighten_mono {b : Bounds} (h : ∀ i j, b i j ≤ m i j) (i j : Idx) :
    octagonTighten b i j ≤ octagonTighten m i j := by
  have half : Monotone (fun x : R => x / 2) :=
    fun _ _ hxy => div_le_div_of_nonneg_right hxy zero_le_two
  exact min_le_min (h i j) (half.withTop_map (add_le_add (h _ _) (h _ _)))

-- Traverse the same list twice: d omits all tightening, u performs it in every round.
-- In particular u is bounded by the result of tightening d only in the last round.
private lemma compare_passes (hc : IsCoherent m) {s : Idx → R} (hs : s ∈ dbmDomain m)
    (l : List (Fin n)) :
    let d := l.foldl (fun b k => octagonClosureStep k b) m
    let u := l.foldl (fun b k => octagonTighten (octagonClosureStep k b)) m
    IsCoherent d ∧ s ∈ dbmDomain d ∧ (∀ i j, d i j ≤ m i j) ∧ (∀ i j, u i j ≤ d i j) ∧
    ∀ v : Idx, v.1 ∈ l → d v v = 0 ∧ Through d v ∧ ∀ j, u v j ≤ octagonTighten d v j := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨hc, hs, fun _ _ => le_rfl, fun _ _ => le_rfl, by simp⟩
  | append_singleton l k ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hcoh, hmem, hle, hcmp, hdone⟩ := ih
    have hstep := round_mono hcmp k
    refine ⟨hcoh.octagonClosureStep k, mem_round hmem k,
      fun i j => (round_le hmem k i j).trans (hle i j),
      fun i j => (min_le_left _ _).trans (hstep i j), ?_⟩
    intro v hv
    refine ⟨by simp [octagonClosureStep], through_round hmem k v ?_, tighten_mono hstep v⟩
    rcases List.mem_append.mp hv with h | h
    · exact .inr (hdone v h).2.1
    exact .inl (List.mem_singleton.mp h)

end Comparison

/-! ### A finite potential with two sources -/

-- A translated feasible potential caps the two (possibly infinite) distance cones.
private lemma capped_cones {ι : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {m : Matrix ι ι (WithTop R)} {s : ι → R} (hs : s ∈ dbmDomain m)
    (tri : ∀ v, Through m v) (i r : ι) (c K : R) :
    ∃ t ∈ dbmDomain m, ∀ v, (↑(t v) : WithTop R) =
      min (min (m i v) (↑c + m r v)) ↑(s v + K) := by
  let f (v : ι) := min (min (m i v) (↑c + m r v)) ↑(s v + K)
  have fin (v : ι) : f v ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  let t (v : ι) := (f v).untop (fin v)
  have ht (v : ι) : ↑(t v) = f v := WithTop.coe_untop _ _
  refine ⟨t, mem_dbmDomain_iff.mpr ?_, ht⟩
  intro v w b h
  have cap : s w + K ≤ s v + K + b := by
    rw [add_right_comm (s v)]
    exact add_le_add (sub_le_iff_le_add'.mp (mem_dbmDomain_iff.mp hs v w b h)) le_rfl
  rw [sub_le_iff_le_add', ← WithTop.coe_le_coe (α := R), WithTop.coe_add, ht, ht, ← h]
  simp only [f, min_add, add_assoc]
  refine min_le_min (min_le_min (tri v i w) (add_le_add le_rfl (tri v r w))) ?_
  rw [h, ← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr cap

private abbrev variation [AddCommGroup R] (s : Fin n → R) (i j : Idx) : R :=
  (if j.2 then -s j.1 else s j.1) - (if i.2 then -s i.1 else s i.1)

section Saturation

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)}

-- Choose the height of the second cone. A missing endpoint imposes no restriction.
private lemma cone_height {x y : WithTop R} {a : R} (h : ↑a ≤ (x + y).map (· / 2)) :
    ∃ c : R, ↑(c + a) ≤ x ∧ (a : WithTop R) ≤ ↑c + y := by
  cases x with
  | top =>
    cases y with
    | top => exact ⟨0, le_top, by simp⟩
    | coe b => exact ⟨a - b, le_top, by rw [← WithTop.coe_add, sub_add_cancel]⟩
  | coe b =>
    refine ⟨b - a, by rw [sub_add_cancel], ?_⟩
    cases y with
    | top => simp
    | coe d =>
      rw [← WithTop.coe_add, WithTop.map_coe, WithTop.coe_le_coe] at h
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      linarith

-- Coherence makes the reflected, negated potential feasible as well. Averaging the two
-- gives the signed extension of an assignment on the original variables.
private lemma antisymmetrize (hc : IsCoherent m) {t : Idx → R} (ht : t ∈ dbmDomain m) :
    ∃ s ∈ octagonDomain m, ∀ i : Idx,
      (if i.2 then -s i.1 else s i.1) = (t i - t (i.1, !i.2)) / 2 := by
  let s (v : Fin n) := (t (v, false) - t (v, true)) / 2
  have he (i : Idx) : (if i.2 then -s i.1 else s i.1) = (t i - t (i.1, !i.2)) / 2 := by
    rcases i with ⟨v, _ | _⟩
    · rfl
    · simp [s, ← neg_div, neg_sub]
  refine ⟨s, mem_octagonDomain.mpr (mem_dbmDomain_iff.mpr ?_), he⟩
  intro i j b hij
  rw [he, he]
  have hrev := mem_dbmDomain_iff.mp ht _ _ b ((isCoherent_def.mp hc i j).symm.trans hij)
  linarith only [mem_dbmDomain_iff.mp ht i j b hij, hrev]

-- The construction uses only inequalities at the four distinguished forms, so it still
-- works if some coincide. No finite upper bound on the entry itself is required.
private lemma reach_tightening (hc : IsCoherent m) (diag : ∀ v, m v v = 0)
    (tri : ∀ v, Through m v) {s : Idx → R} (hs : s ∈ dbmDomain m) (i j : Idx) (a : R)
    (ha : ↑a ≤ octagonTighten m i j) : ∃ x ∈ octagonDomain m, a ≤ variation x i j := by
  let i' := (i.1, !i.2)
  let j' := (j.1, !j.2)
  obtain ⟨hij, hhalf⟩ := le_min_iff.mp ha
  obtain ⟨c, hca, hac⟩ := cone_height hhalf
  let K := max (a - s j) (c + a - s i')
  have hK : a ≤ s j + K := sub_le_iff_le_add'.mp (le_max_left _ _)
  have hK' : c + a ≤ s i' + K := sub_le_iff_le_add'.mp (le_max_right _ _)
  obtain ⟨t, ht, htval⟩ := capped_cones hs tri i j' c K
  have hi : t i ≤ 0 := by
    apply WithTop.coe_le_coe.mp
    rw [htval, WithTop.coe_zero, ← diag i]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hj' : t j' ≤ c := by
    apply WithTop.coe_le_coe.mp
    rw [htval, diag, add_zero]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hj : a ≤ t j := by
    apply WithTop.coe_le_coe.mp
    rw [htval]
    exact le_min (le_min hij hac) (WithTop.coe_le_coe.mpr hK)
  have hi' : c + a ≤ t i' := by
    apply WithTop.coe_le_coe.mp
    rw [htval]
    refine le_min (le_min hca ?_) (WithTop.coe_le_coe.mpr hK')
    rw [WithTop.coe_add]
    exact add_le_add le_rfl (hij.trans_eq (isCoherent_def.mp hc i j))
  obtain ⟨x, hx, he⟩ := antisymmetrize hc ht
  refine ⟨x, hx, ?_⟩
  rw [variation, he, he]
  dsimp only [i', j'] at hi' hj'
  linarith only [hi, hj, hi', hj']

end Saturation

/-! ### Characterization by signed differences -/

-- At infinity this means unboundedness; at a finite entry it means attainment.
private def Reaches [AddCommGroup R] [LinearOrder R] (m : Bounds) : Prop :=
  ∀ i j (a : R), ↑a ≤ m i j → ∃ s ∈ octagonDomain m, a ≤ variation s i j

section Semantics

variable [AddCommGroup R] [LinearOrder R] [NoTopOrder R]
  {m b : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)}

private lemma Reaches.bound (hr : Reaches m) (i j : Idx) {z : WithTop R}
    (h : ∀ s ∈ octagonDomain m, ↑(variation s i j) ≤ z) : m i j ≤ z := by
  apply WithTop.forall_coe_le_iff_le.mp
  intro a ha
  obtain ⟨s, hs, hsa⟩ := hr i j a ha
  exact (WithTop.coe_le_coe.mpr hsa).trans (h s hs)

private lemma Reaches.subset_iff (hr : Reaches m) :
    octagonDomain m ⊆ octagonDomain b ↔ ∀ i j, m i j ≤ b i j := by
  constructor
  · intro h i j
    exact hr.bound i j fun s hs => mem_dbmDomain.mp (mem_octagonDomain.mp (h hs)) i j
  · intro h s hs
    exact mem_octagonDomain.mpr (dbmDomain_mono h (mem_octagonDomain.mp hs))

private lemma Reaches.unique (hr : Reaches m) (hb : Reaches b)
    (he : octagonDomain m = octagonDomain b) : m = b :=
  Matrix.ext fun i j => le_antisymm (hr.subset_iff.mp he.subset i j)
    (hb.subset_iff.mp he.symm.subset i j)

end Semantics

section Characterization

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R)}

private lemma reaches_closure (hc : IsCoherent m) (hne : (octagonDomain m).Nonempty) :
    Reaches (strongClosure m) := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨hcoh, hmem, hle, _, hdone⟩ :=
    compare_passes hc (mem_octagonDomain.mp hs) (List.finRange n)
  have hall (v : Idx) := hdone v (List.mem_finRange v.1)
  intro i j a ha
  obtain ⟨x, hx, hax⟩ := reach_tightening hcoh (fun v => (hall v).1)
    (fun v => (hall v).2.1) hmem i j a (ha.trans ((hall i).2.2 j))
  refine ⟨x, ?_, hax⟩
  rw [octagonDomain_strongClosure ⟨s, hs⟩]
  exact mem_octagonDomain.mpr (dbmDomain_mono hle (mem_octagonDomain.mp hx))

private lemma reaches_of_closed (hm : IsStronglyClosed m) (hne : (octagonDomain m).Nonempty) :
    Reaches m := by
  obtain ⟨hc, hd, ht, hh⟩ := (isStronglyClosed_iff_le_half m).mp hm
  obtain ⟨s, hs⟩ := hne
  intro i j a ha
  exact reach_tightening hc hd (fun k i j => ht i j k) (mem_octagonDomain.mp hs) i j a
    (le_min ha (ha.trans (hh i j)))

-- Every signed difference is the average of the two corresponding unary expressions.
private lemma unary_bound {s : Fin n → R} (hs : s ∈ octagonDomain m) (i j : Idx) :
    ↑(variation s i j) ≤ (m i (i.1, !i.2) + m (j.1, !j.2) j).map (· / 2) := by
  have h : variation s i j + variation s i j =
      variation s i (i.1, !i.2) + variation s (j.1, !j.2) j := by
    rcases i with ⟨i, u⟩
    rcases j with ⟨j, v⟩
    cases u <;> cases v <;> simp [variation] <;> linarith
  have hd := mem_dbmDomain.mp (mem_octagonDomain.mp hs)
  have hu : (↑(variation s i j + variation s i j) : WithTop R) ≤
      m i (i.1, !i.2) + m (j.1, !j.2) j := by
    rw [h, WithTop.coe_add]
    exact add_le_add (hd _ _) (hd _ _)
  have half : Monotone (fun x : R => x / 2) :=
    fun _ _ hxy => div_le_div_of_nonneg_right hxy zero_le_two
  simpa only [WithTop.map_coe, add_self_div_two] using half.withTop_map hu

private lemma closed_of_reaches (hc : IsCoherent m) (hne : (octagonDomain m).Nonempty)
    (hr : Reaches m) : IsStronglyClosed m := by
  apply (isStronglyClosed_iff_le_half m).mpr
  refine ⟨hc, ?_, ?_, fun i j => hr.bound i j fun _ hs => unary_bound hs i j⟩
  · obtain ⟨s, hs⟩ := hne
    intro i
    refine le_antisymm (hr.bound i i fun _ _ => by simp [variation]) ?_
    simpa using mem_dbmDomain.mp (mem_octagonDomain.mp hs) i i
  · intro i j k
    exact hr.bound i j fun _ hs => twoEdges (mem_octagonDomain.mp hs) i j k

private lemma normalForm (m : Bounds) (hc : IsCoherent m) (hne : (octagonDomain m).Nonempty) :
    (m = strongClosure m ↔ IsStronglyClosed m) ∧
    (∀ i j (a : R), strongClosure m i j = ↑a → ∃ s ∈ octagonDomain m, variation s i j = a) ∧
    (IsCoherent (strongClosure m) ∧ octagonDomain (strongClosure m) = octagonDomain m ∧
      ∀ b : Bounds, IsCoherent b → octagonDomain b = octagonDomain m →
        ∀ i j, strongClosure m i j ≤ b i j) ∧
    ∀ b : Bounds, IsCoherent b → (octagonDomain b).Nonempty →
      (octagonDomain m ⊆ octagonDomain b ↔ ∀ i j, strongClosure m i j ≤ b i j) ∧
      (octagonDomain m = octagonDomain b ↔ strongClosure m = strongClosure b) := by
  have hr := reaches_closure hc hne
  have hd := octagonDomain_strongClosure hne
  refine ⟨?_, ?_, ⟨hc.strongClosure, hd, ?_⟩, ?_⟩
  · constructor
    · intro h
      exact closed_of_reaches hc hne (h.symm ▸ hr)
    · intro h
      exact (reaches_of_closed h hne).unique hr hd.symm
  · intro i j a ha
    obtain ⟨s, hs, hsa⟩ := hr i j a ha.ge
    exact ⟨s, hd ▸ hs, le_antisymm (mem_dbmDomain_iff.mp (mem_octagonDomain.mp hs) i j a ha) hsa⟩
  · intro b _ he
    exact hr.subset_iff.mp (hd.trans he.symm).subset
  · intro b hbc hbne
    have hbd := octagonDomain_strongClosure hbne
    constructor
    · rw [← hd]
      exact hr.subset_iff
    · constructor
      · intro he
        exact hr.unique (reaches_closure hbc hbne) (hd.trans (he.trans hbd.symm))
      · intro he
        rw [← hd, ← hbd, he]

end Characterization

/-- **Strong closure is a normal form for octagons.** Let $\mathbb{I}$ be $\mathbb{Q}$ or
$\mathbb{R}$. Let $m$ be a coherent matrix with entries in $\mathbb{I} \cup \{+\infty\}$, indexed
by the $2n$ signed forms of $n$ variables, whose octagon $D^+(m)$ (`octagonDomain`) is nonempty,
and let $m^\bullet$ be its strong closure (`strongClosure`). For an assignment $s$, write
$\hat s$ for its signed extension, with values $s_k$ and $-s_k$ at the positive and negative forms
of $v_k$. Then:
1. $m = m^\bullet$ if and only if $m$ is strongly closed (`IsStronglyClosed`);
2. (saturation) for all $i, j$ with $m^\bullet_{ij}$ finite there is $s \in D^+(m)$ with
   $\hat s_j - \hat s_i = m^\bullet_{ij}$;
3. (normal form) $m^\bullet$ is the least coherent matrix, for the pointwise order, among those
   with the same octagon as $m$: it is coherent, $D^+(m^\bullet) = D^+(m)$, and
   $m^\bullet_{ij} \le b_{ij}$ for all $i, j$ and every coherent $b$ with $D^+(b) = D^+(m)$;
4. (inclusion and equality) for every coherent $b$ whose octagon is nonempty,
   $D^+(m) \subseteq D^+(b)$ if and only if $m^\bullet_{ij} \le b_{ij}$ for all $i, j$, and
   $D^+(m) = D^+(b)$ if and only if $m^\bullet = b^\bullet$.

Source: [A. Miné, *The Octagon Abstract Domain* (§V.C, Theorem 4, and §VI.A,
Theorem 5)][mine2001octagon], for $\mathbb{I} \ne \mathbb{Z}$, that is, $\mathbb{Q}$ or
$\mathbb{R}$. -/
public theorem octagon_strongClosure_normalForm (n : ℕ) :
    (∀ m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop ℚ), IsCoherent m →
      (octagonDomain m).Nonempty →
      (m = strongClosure m ↔ IsStronglyClosed m) ∧
      (∀ i j (a : ℚ), strongClosure m i j = ↑a → ∃ s ∈ octagonDomain m,
        (if j.2 then -s j.1 else s j.1) - (if i.2 then -s i.1 else s i.1) = a) ∧
      (IsCoherent (strongClosure m) ∧ octagonDomain (strongClosure m) = octagonDomain m ∧
        ∀ b : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop ℚ), IsCoherent b →
          octagonDomain b = octagonDomain m → ∀ i j, strongClosure m i j ≤ b i j) ∧
      ∀ b : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop ℚ), IsCoherent b →
        (octagonDomain b).Nonempty →
        (octagonDomain m ⊆ octagonDomain b ↔ ∀ i j, strongClosure m i j ≤ b i j) ∧
        (octagonDomain m = octagonDomain b ↔ strongClosure m = strongClosure b)) ∧
    (∀ m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop ℝ), IsCoherent m →
      (octagonDomain m).Nonempty →
      (m = strongClosure m ↔ IsStronglyClosed m) ∧
      (∀ i j (a : ℝ), strongClosure m i j = ↑a → ∃ s ∈ octagonDomain m,
        (if j.2 then -s j.1 else s j.1) - (if i.2 then -s i.1 else s i.1) = a) ∧
      (IsCoherent (strongClosure m) ∧ octagonDomain (strongClosure m) = octagonDomain m ∧
        ∀ b : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop ℝ), IsCoherent b →
          octagonDomain b = octagonDomain m → ∀ i j, strongClosure m i j ≤ b i j) ∧
      ∀ b : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop ℝ), IsCoherent b →
        (octagonDomain b).Nonempty →
        (octagonDomain m ⊆ octagonDomain b ↔ ∀ i j, strongClosure m i j ≤ b i j) ∧
        (octagonDomain m = octagonDomain b ↔ strongClosure m = strongClosure b)) :=
  ⟨normalForm, normalForm⟩

end Cslib.StaticAnalysis
