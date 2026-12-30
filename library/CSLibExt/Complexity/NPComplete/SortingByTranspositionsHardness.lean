/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.SortingByTranspositionsDefs
import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Hardness of sorting by transpositions

At the tight budget, each move has to repair three adjacencies. Record each broken
adjacency by the pair of its desired and actual right endpoints. When these pairs
are the edges of disjoint oriented triangles, a move repairs three exactly when it
cuts a triangle in cyclic order. Its effect on the word of remaining edges is to
delete those three letters and exchange the two intervening factors.

We reduce from exact hitting set, using its proved SAT reduction. One choice per
occurrence position supplies two tracks of opposite polarity. A rectangular array
connects the tracks to the clauses for nonemptiness and pairwise exclusion. All
clauses must send before the feedback wire can fire. We read a consistent choice
at that boundary, and conversely give deadlines for a full elimination from a solution.

## References

L. Bulteau, G. Fertin and I. Rusu, "Sorting by transpositions is difficult", SIAM Journal on
Discrete Mathematics 26 (2012), 1148-1180, doi:10.1137/110851390,
arXiv:1011.1157 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

variable {α : Type}

private inductive Clears (ρ : α → α) : List α → Prop where
  | nil : Clears ρ []
  | step (A B C D : List α) (x y z : α) (hxy : ρ x = y) (hyz : ρ y = z) (hzx : ρ z = x)
      (rest : Clears ρ (A ++ C ++ B ++ D)) : Clears ρ (A ++ x :: (B ++ y :: (C ++ z :: D)))

private abbrev Move := ℕ × ℕ × ℕ

private def applyMove (l : List ℕ) (o : Move) : List ℕ := transposition l o.1 o.2.1 o.2.2

private def Legal (n : ℕ) (o : Move) : Prop :=
  0 < o.1 ∧ o.1 < o.2.1 ∧ o.2.1 < o.2.2 ∧ o.2.2 ≤ n

private def stop (a : ℕ) (l : List ℕ) : ℕ := l.foldl (fun _ b => b) a

private def gap (f : ℕ → ℕ) (a b : ℕ) : List (ℕ × ℕ) :=
  if f a = b then [] else [(f a, b)]

private def gaps (f : ℕ → ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | a, b :: l => gap f a b ++ gaps f b l

private theorem gaps_append (f : ℕ → ℕ) (a : ℕ) (A B : List ℕ) :
    gaps f a (A ++ B) = gaps f a A ++ gaps f (stop a A) B := by
  induction A generalizing a with
  | nil => simp [gaps, stop]
  | cons x A ih => simp [gaps, ih, stop]

private theorem gaps_parts (f : ℕ → ℕ) (a b c d : ℕ) (A B C D : List ℕ) :
    gaps f a (A ++ b :: (B ++ c :: (C ++ d :: D))) =
      gaps f a A ++ gap f (stop a A) b ++ gaps f b B ++ gap f (stop b B) c ++
        gaps f c C ++ gap f (stop c C) d ++ gaps f d D := by
  simp only [gaps_append, gaps, List.append_assoc]

private theorem split_gap (f : ℕ → ℕ) {a u v : ℕ} {l : List ℕ} {P Q : List (ℕ × ℕ)}
    (h : gaps f a l = P ++ (u, v) :: Q) :
    ∃ A B, l = A ++ v :: B ∧ gaps f a A = P ∧ f (stop a A) = u ∧ gaps f v B = Q := by
  induction l generalizing a P with
  | nil => simp [gaps] at h
  | cons b l ih =>
    simp only [gaps, gap] at h
    split at h
    · rename_i hab
      obtain ⟨A, B, rfl, hP, hu, hQ⟩ := ih (by simpa using h)
      exact ⟨b :: A, B, rfl, by simp [gaps, gap, hab, hP], hu, hQ⟩
    · rename_i hab
      cases P with
      | nil =>
        simp only [List.nil_append, List.singleton_append, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, hQ⟩ := h
        exact ⟨[], l, rfl, rfl, rfl, hQ⟩
      | cons p P =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨A, B, rfl, hP, hu, hQ⟩ := ih h
        exact ⟨b :: A, B, rfl, by simp [gaps, gap, hab, hP], hu, hQ⟩

private def cuts (A B C : List ℕ) : Move :=
  (A.length + 1, A.length + B.length + 2, A.length + B.length + C.length + 3)

private theorem exchange (a b c d : ℕ) (A B C D : List ℕ) :
    applyMove (a :: (A ++ b :: (B ++ c :: (C ++ d :: D)))) (cuts A B C) =
      a :: (A ++ c :: (C ++ b :: (B ++ d :: D))) := by
  have aux (U V W X : List ℕ) :
      transposition (U ++ (V ++ (W ++ X))) U.length (U.length + V.length)
        (U.length + V.length + W.length) = U ++ (W ++ (V ++ X)) := by
    simp only [transposition, ← List.drop_drop, Nat.add_sub_cancel_left, List.take_left,
      List.drop_left, List.append_assoc]
  simpa [applyMove, cuts, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.reduceAdd] using
    aux (a :: A) (b :: B) (c :: C) (d :: D)

private theorem cut_at (l : List ℕ) (n : ℕ) (h : n < l.length) :
    ∃ A b B, l = A ++ b :: B ∧ A.length = n := by
  exact ⟨l.take n, l[n], l.drop (n + 1), by rw [← List.drop_eq_getElem_cons h,
    List.take_append_drop], by simp [Nat.min_eq_left h.le]⟩

private theorem split_move {l : List ℕ} {o : Move} (h : Legal l.length o) :
    ∃ A b B c C d D, l = A ++ b :: (B ++ c :: (C ++ d :: D)) ∧ o = cuts A B C := by
  obtain ⟨i, j, k⟩ := o
  simp only [Legal] at h
  obtain ⟨A, b, l, rfl, hA⟩ := cut_at l (i - 1) (by omega)
  simp only [List.length_append, List.length_cons] at h
  obtain ⟨B, c, l, rfl, hB⟩ := cut_at l (j - i - 1) (by omega)
  simp only [List.length_append, List.length_cons] at h
  obtain ⟨C, d, D, rfl, hC⟩ := cut_at l (k - j - 1) (by omega)
  exact ⟨A, b, B, c, C, d, D, rfl, by simp only [cuts, Prod.mk.injEq]; omega⟩

private theorem perm_exchange (b c d : ℕ) (A B C D : List ℕ) :
    (A ++ c :: (C ++ b :: (B ++ d :: D))).Perm (A ++ b :: (B ++ c :: (C ++ d :: D))) := by
  simpa only [List.append_assoc, List.cons_append] using
    ((List.perm_append_comm (l₁ := c :: C) (l₂ := b :: B)).append_right (d :: D)).append_left A

private def edge (ρ : α → α) (r : α → ℕ) (x : α) := (r (ρ x), r x)

/-- A full elimination gives a path through all the atoms, even before they are ranked. -/
private theorem Clears.realize {ρ : α → α} {w : List α} (hw : Clears ρ w)
    (f : ℕ → ℕ) (r : α → ℕ) {a : ℕ} {l : List ℕ} (h : gaps f a l = w.map (edge ρ r)) :
    ∃ (ops : List Move) (t : List ℕ), ops.length * 3 = w.length ∧
      (∀ o ∈ ops, Legal l.length o) ∧ ops.foldl applyMove (a :: l) = a :: t ∧
      t.Perm l ∧ gaps f a t = [] := by
  induction hw generalizing l with
  | nil => exact ⟨[], l, rfl, by simp, rfl, .refl _, h⟩
  | step P Q R S x y z hxy hyz hzx _ ih =>
    simp only [List.map_append, List.map_cons, edge, hxy, hyz, hzx] at h
    obtain ⟨A, l, rfl, hA, ha, h⟩ := split_gap f h
    obtain ⟨B, l, rfl, hB, hb, h⟩ := split_gap f h
    obtain ⟨C, D, rfl, hC, hc, hD⟩ := split_gap f h
    have hp := perm_exchange (r x) (r y) (r z) A B C D
    obtain ⟨ops, t, hn, hl, ht, hp', hg⟩ := ih (l := A ++ r y :: (C ++ r x :: (B ++ r z :: D)))
      (by simp [gaps_parts, gap, ha, hb, hc, hA, hB, hC, hD])
    refine ⟨cuts A B C :: ops, t, ?_, ?_, ?_, hp'.trans hp, hg⟩
    · simp only [List.length_append, List.length_cons] at hn ⊢
      omega
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · simp only [Legal, cuts, List.length_append, List.length_cons]; omega
      · rw [← hp.length_eq]; exact hl o ho
    · rw [List.foldl_cons, exchange, ht]

private theorem gap_length (f : ℕ → ℕ) (a b : ℕ) : (gap f a b).length ≤ 1 := by
  unfold gap; split <;> simp

private theorem gaps_bound (f : ℕ → ℕ) (ops : List Move) {a : ℕ} {l : List ℕ}
    (hl : ∀ o ∈ ops, Legal l.length o) (hs : ∃ t, ops.foldl applyMove (a :: l) = a :: t ∧
      gaps f a t = []) : (gaps f a l).length ≤ ops.length * 3 := by
  induction ops generalizing l with
  | nil =>
    obtain ⟨t, he, hg⟩ := hs
    simp only [List.foldl_nil, List.cons.injEq] at he
    simp [he.2, hg]
  | cons o ops ih =>
    obtain ⟨A, b, B, c, C, d, D, rfl, rfl⟩ := split_move (hl o (by simp))
    rw [List.foldl_cons, exchange] at hs
    have hp := perm_exchange b c d A B C D
    have hi := ih (fun u hu => by rw [hp.length_eq]; exact hl u (by simp [hu])) hs
    have hb := gap_length f (stop a A) b
    have hc := gap_length f (stop b B) c
    have hd := gap_length f (stop c C) d
    simp only [gaps_parts, List.length_append, List.length_cons] at hi ⊢
    omega

private theorem exact_gaps (f : ℕ → ℕ) {a b c d : ℕ} {A B C D : List ℕ} {k : ℕ}
    (h : (gaps f a (A ++ b :: (B ++ c :: (C ++ d :: D)))).length = (k + 1) * 3)
    (h' : (gaps f a (A ++ c :: (C ++ b :: (B ++ d :: D)))).length ≤ k * 3) :
    f (stop a A) ≠ b ∧ f (stop b B) ≠ c ∧ f (stop c C) ≠ d ∧
    f (stop a A) = c ∧ f (stop b B) = d ∧ f (stop c C) = b ∧
    (gaps f a (A ++ c :: (C ++ b :: (B ++ d :: D)))).length = k * 3 := by
  have hb := gap_length f (stop a A) b
  have hc := gap_length f (stop b B) c
  have hd := gap_length f (stop c C) d
  simp only [gaps_parts, List.length_append] at h h' ⊢
  have aux (i j : ℕ) : (gap f i j).length = 0 ↔ f i = j := by simp [gap]
  simp only [ne_eq, ← aux]
  omega

/-- With no cuts to spare, every cut is at a broken adjacency and every join is correct. -/
private theorem clears_of_tight {ρ : α → α} (f : ℕ → ℕ) (r : α → ℕ) (ops : List Move)
    {a : ℕ} {l : List ℕ} {w : List α}
    (hinj : ∀ x ∈ w, ∀ y ∈ w, r (ρ x) = r y → ρ x = y)
    (hg : gaps f a l = w.map (edge ρ r)) (hk : ops.length * 3 ≤ w.length)
    (hl : ∀ o ∈ ops, Legal l.length o) (hs : ∃ t, ops.foldl applyMove (a :: l) = a :: t ∧
      gaps f a t = []) : Clears ρ w := by
  have hbound := gaps_bound f ops hl hs
  rw [hg, List.length_map] at hbound
  have he := Nat.le_antisymm hbound hk
  clear hk hbound
  induction ops generalizing l w with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, List.length_eq_zero_iff] at he
    rw [he]; exact .nil
  | cons o ops ih =>
    obtain ⟨A, b, B, c, C, d, D, rfl, rfl⟩ := split_move (hl o (by simp))
    rw [List.foldl_cons, exchange] at hs
    have hp := perm_exchange b c d A B C D
    have hl' : ∀ u ∈ ops, Legal (A ++ c :: (C ++ b :: (B ++ d :: D))).length u := by
      intro u hu; rw [hp.length_eq]; exact hl u (by simp [hu])
    obtain ⟨hb, hc, hd, ha', hb', hc', hn⟩ := exact_gaps f
      (by rw [hg, List.length_map, he, List.length_cons]) (gaps_bound f ops hl' hs)
    rw [gaps_parts] at hg
    simp only [gap, hb, hc, hd, ↓reduceIte, List.append_assoc, List.singleton_append] at hg
    obtain ⟨P, w, rfl, hP, h⟩ := List.map_eq_append_iff.mp hg.symm
    obtain ⟨x, w, rfl, hx, h⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨Q, w, rfl, hQ, h⟩ := List.map_eq_append_iff.mp h
    obtain ⟨y, w, rfl, hy, h⟩ := List.map_eq_cons_iff.mp h
    obtain ⟨R, w, rfl, hR, h⟩ := List.map_eq_append_iff.mp h
    obtain ⟨z, S, rfl, hz, hS⟩ := List.map_eq_cons_iff.mp h
    simp only [edge, Prod.mk.injEq] at hx hy hz
    refine .step P Q R S x y z (hinj x (by simp) y (by simp) ?_)
      (hinj y (by simp) z (by simp) ?_) (hinj z (by simp) x (by simp) ?_) ?_
    · exact hx.1.trans (ha'.trans hy.2.symm)
    · exact hy.1.trans (hb'.trans hz.2.symm)
    · exact hz.1.trans (hc'.trans hx.2.symm)
    · have sub : P ++ R ++ Q ++ S ⊆ P ++ x :: (Q ++ y :: (R ++ z :: S)) := by
        intro i hi; simp only [List.mem_append, List.mem_cons] at hi ⊢; tauto
      refine ih (fun u hu v hv => hinj u (sub hu) v (sub hv)) ?_ hl' hs ?_
      · simp [gaps_parts, gap, ha', hb', hc', hP, hQ, hR, hS]
      · simp only [List.length_append, List.length_cons] at he ⊢; omega

/-! ### Ranking the prescribed path -/

private def walk (f : ℕ → ℕ) (a n : ℕ) := (List.range (n + 1)).map fun i => f^[i] a

private theorem walk_succ (f : ℕ → ℕ) (a n : ℕ) :
    walk f a (n + 1) = a :: walk f (f a) n := by
  unfold walk
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

private theorem gaps_nil_iff (f : ℕ → ℕ) (a : ℕ) (l : List ℕ) :
    gaps f a l = [] ↔ a :: l = walk f a l.length := by
  induction l generalizing a with
  | nil => simp [gaps, walk]
  | cons b l ih =>
    rw [List.length_cons, walk_succ]
    by_cases h : f a = b
    · simp [gaps, gap, h, ih]
    · have e : ∀ n, (walk f (f a) n).head? = some (f a) := by
        intro n; simp [walk, List.range_succ_eq_map]
      simp only [gaps, gap, h, ↓reduceIte, List.singleton_append, List.cons_ne_nil,
        false_iff, List.cons.injEq, true_and]
      intro hx
      exact h (Option.some.inj ((e l.length).symm.trans (by rw [← hx]; rfl)))

private theorem walk_nat (n : ℕ) : walk Nat.succ 0 n = List.range (n + 1) := by
  have he (i : ℕ) : Nat.succ^[i] 0 = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih]
  simp [walk, he]

private theorem walk_entry {f : ℕ → ℕ} {n i : ℕ} (hi : i < (walk f 0 n).length) :
    (walk f 0 n)[i] = f^[i] 0 := by simp only [walk, List.getElem_map, List.getElem_range]

private theorem map_idxOf {l : List ℕ} (h : l.Nodup) :
    l.map (fun i => l.idxOf i) = List.range l.length := by
  refine List.ext_getElem (by simp) fun i hi hi' => ?_
  rw [List.getElem_map, List.getElem_range, h.idxOf_getElem]

private theorem walk_idx {f : ℕ → ℕ} {n : ℕ} (hp : (walk f 0 n).Perm (List.range (n + 1)))
    (hf : f n = n) :
    (walk f 0 n).idxOf 0 = 0 ∧ (walk f 0 n).idxOf n = n ∧
    ∀ i < n, (walk f 0 n).idxOf (f i) = (walk f 0 n).idxOf i + 1 := by
  let t := walk f 0 n
  have hlen : t.length = n + 1 := by simp [t, walk]
  have hn : t.Nodup := hp.nodup_iff.mpr List.nodup_range
  have step (i : ℕ) (hi : i ∈ t) (hlt : t.idxOf i < n) : t.idxOf (f i) = t.idxOf i + 1 := by
    have hi' := List.idxOf_lt_length_of_mem hi
    have he : f^[t.idxOf i] 0 = i := (walk_entry hi').symm.trans (List.getElem_idxOf hi')
    have hs := hn.idxOf_getElem (t.idxOf i + 1) (by omega)
    rw [walk_entry, Function.iterate_succ_apply', he] at hs
    exact hs
  have hm (i : ℕ) (hi : i ≤ n) : i ∈ t := hp.mem_iff.mpr (List.mem_range.mpr (by omega))
  have hlast : t.idxOf n = n := by
    have h := List.idxOf_lt_length_of_mem (hm n le_rfl)
    by_contra! he
    have hs := step n (hm n le_rfl) (by omega)
    rw [hf] at hs
    omega
  refine ⟨by simp [walk, List.range_succ_eq_map], hlast, fun i hi => step i (hm i hi.le) ?_⟩
  have h := List.idxOf_lt_length_of_mem (hm i hi.le)
  have hne : t.idxOf i ≠ t.idxOf n := mt (List.idxOf_inj (hm i hi.le)).mp hi.ne
  omega

private theorem gaps_map (f r : ℕ → ℕ) (ρ : α → α) (d : α → ℕ) (l : List α) (j : ℕ)
    (h : ∀ i (hi : i < l.length), d l[i] = j + i + 1 ∧
      f (r (j + i)) = r (d (ρ l[i])) ∧ r (d (ρ l[i])) ≠ r (d l[i])) :
    gaps f (r j) ((List.range' (j + 1) l.length).map r) = l.map (edge ρ (r ∘ d)) := by
  induction l generalizing j with
  | nil => simp [gaps]
  | cons x l ih =>
    obtain ⟨hx, hf, hne⟩ := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hx hf hne
    rw [List.length_cons, List.range'_succ, List.map_cons, gaps, ih]
    · simp [gap, hf, ← hx, hne, edge]
    · intro i hi
      have hi' := h (i + 1) (by simpa)
      rw [List.getElem_cons_succ, show j + (i + 1) = j + 1 + i by omega] at hi'
      exact hi'

section

variable [DecidableEq α]

private def dest (w : List α) (x : α) := w.idxOf x + 1

private def jump (ρ : α → α) (w : List α) (i : ℕ) :=
  (w.map (fun x => dest w (ρ x))).getD i w.length

private def path (ρ : α → α) (w : List α) := walk (jump ρ w) 0 w.length

private def ranked (ρ : α → α) (w : List α) : SortingByTranspositionsInstance :=
  ((List.range (w.length + 1)).map (fun i => (path ρ w).idxOf i), w.length / 3)

private theorem initial_gaps {ρ : α → α} {w : List α} (hn : w.Nodup)
    (hr : ∀ x ∈ w, ρ x ∈ w ∧ ρ x ≠ x) (f r : ℕ → ℕ)
    (hs : ∀ i < w.length, f (r i) = r (jump ρ w i))
    (hi : ∀ i ≤ w.length, ∀ j ≤ w.length, r i = r j → i = j) :
    gaps f (r 0) ((List.range' 1 w.length).map r) = w.map (edge ρ (r ∘ dest w)) := by
  refine gaps_map f r ρ (dest w) w 0 fun i h => ?_
  have hm := List.getElem_mem h
  have hx := hr w[i] hm
  rw [Nat.zero_add, hs i h]
  refine ⟨by rw [dest, hn.idxOf_getElem], ?_, ?_⟩
  · rw [jump, List.getD_eq_getElem _ _ (by simpa), List.getElem_map]
  · intro he
    have eq := hi _ (List.idxOf_lt_length_of_mem hx.1) _ (List.idxOf_lt_length_of_mem hm) he
    exact hx.2 ((List.idxOf_inj hx.1).mp (Nat.succ.inj eq))

private theorem path_perm {ρ : α → α} {w : List α} (hn : w.Nodup)
    (hr : ∀ x ∈ w, ρ x ∈ w ∧ ρ x ≠ x) (h : Clears ρ w) :
    (path ρ w).Perm (List.range (w.length + 1)) := by
  have hg := initial_gaps hn hr (jump ρ w) id (fun _ _ => rfl) (fun _ _ _ _ h => h)
  obtain ⟨_, t, _, _, _, hp, ht⟩ := h.realize _ _ hg
  have he := (gaps_nil_iff _ _ _).mp ht
  simp only [id_eq, List.map_id] at hp he
  rw [hp.length_eq, List.length_range'] at he
  rw [path, ← he, List.range_eq_range', List.range'_succ]
  exact .cons 0 hp

private theorem perm_of_ranked {ρ : α → α} {w : List α} (h : WellFormed (ranked ρ w)) :
    (path ρ w).Perm (List.range (w.length + 1)) := by
  have hp := h.2.1
  simp only [ranked, List.length_map, List.length_range] at hp
  refine List.Perm.symm ((List.nodup_range.subperm ?_).perm_of_length_le (by simp [path, walk]))
  intro i hi
  have hm := hp.mem_iff.mp (List.mem_map_of_mem (f := fun i => (path ρ w).idxOf i) hi)
  apply List.idxOf_lt_length_iff.mp
  simpa [path, walk] using List.mem_range.mp hm

/-- Failure of the successor walk to cover the atoms is detected by well-formedness:
an omitted atom has rank equal to the length of the whole list. -/
private theorem ranked_iff {ρ : α → α} {w : List α} (hn : w.Nodup) (hne : w ≠ [])
    (hr : ∀ x ∈ w, ρ x ∈ w ∧ ρ x ≠ x) :
    (WellFormed (ranked ρ w) ∧ SortingByTranspositionsFeasible (ranked ρ w)) ↔ Clears ρ w := by
  by_cases hp : (path ρ w).Perm (List.range (w.length + 1))
  · let r := fun i => (path ρ w).idxOf i
    have hend : jump ρ w w.length = w.length := List.getD_eq_default _ _ (by simp)
    obtain ⟨h0, hlast, hstep⟩ := walk_idx hp hend
    have hinj (i : ℕ) (hi : i ≤ w.length) (j : ℕ) (_ : j ≤ w.length) (he : r i = r j) : i = j :=
      (List.idxOf_inj (hp.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_of_le hi)))).mp he
    have hg := initial_gaps hn hr Nat.succ r (fun i hi => (hstep i hi).symm) hinj
    let l := (List.range' 1 w.length).map r
    have hl : l.length = w.length := by simp [l]
    have hz : r 0 = 0 := h0
    rw [hz] at hg
    have he : (ranked ρ w).1 = 0 :: l := by
      change (List.range (w.length + 1)).map r = _
      rw [List.range_eq_range', List.range'_succ, List.map_cons, hz]
    have hw : WellFormed (ranked ρ w) := by
      have hlen : (ranked ρ w).1.length = w.length + 1 := by simp [ranked]
      have hnz := List.length_pos_iff.mpr hne
      refine ⟨by omega, ?_, by rw [he]; rfl, ?_⟩
      · have h := hp.symm.map r
        rw [hlen]
        have heq : (path ρ w).map r = List.range (w.length + 1) := by
          simpa only [hp.length_eq, List.length_range] using map_idxOf (hp.nodup_iff.mpr
            List.nodup_range)
        rw [heq] at h
        exact h
      · rw [hlen, Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by omega)]
        change ((List.range (w.length + 1)).map r)[w.length]'(by simp) = _
        rw [List.getElem_map, List.getElem_range]
        exact hlast
    rw [and_iff_right hw]
    unfold SortingByTranspositionsFeasible
    rw [he]
    simp only [List.length_cons, Nat.add_sub_cancel]
    constructor
    · rintro ⟨ops, hk, hv, hs⟩
      change ops.length ≤ w.length / 3 at hk
      refine clears_of_tight Nat.succ (r ∘ dest w) ops ?_ hg (by omega) hv ?_
      · intro x hx y hy eq
        have hm := (hr x hx).1
        exact (List.idxOf_inj hm).mp (Nat.succ.inj (hinj _ (List.idxOf_lt_length_of_mem hm)
          _ (List.idxOf_lt_length_of_mem hy) eq))
      · rw [List.range_eq_range', List.range'_succ] at hs
        refine ⟨List.range' 1 l.length, hs, (gaps_nil_iff _ _ _).mpr ?_⟩
        rw [walk_nat, List.length_range', List.range_eq_range', List.range'_succ]
    · intro h
      obtain ⟨ops, t, hk, hv, heq, hperm, ht⟩ := h.realize _ _ hg
      refine ⟨ops, show ops.length ≤ w.length / 3 by omega, hv, ?_⟩
      have hsort := (gaps_nil_iff _ _ _).mp ht
      rw [walk_nat, hperm.length_eq] at hsort
      exact heq.trans hsort
  · exact iff_of_false (fun h => hp (perm_of_ranked h.1)) (fun h => hp (path_perm hn hr h))

end

/-! ### Cost of the ranking procedure -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

section

variable {β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem rawFilter {l : γ → List α} {p : γ → α → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun c : γ × α => p c.1 c.2) : PolyRaw fun c => (l c).filter (p c) := by
  refine (PolyRaw.listFlatMap (f := fun c a => if p c a then [a] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun c => ?_
  induction l c with
  | nil => rfl
  | cons a t ih => simp only [List.filter_cons, List.flatMap_cons, ih]; split <;> simp

private theorem rawFold {f : β × α → β} (hf : PolyRaw f)
    (hg : ∀ b a, (bitEncode (f (b, a))).length ≤
      (bitEncode b).length + (bitEncode a).length + 1) :
    PolyRaw fun p : β × List α => p.2.foldl (fun b a => f (b, a)) p.1 := by
  refine PolyRaw.foldl hf Polynomial.X fun b l => ?_
  rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
  suffices (bitEncode (l.foldl (fun b a => f (b, a)) b)).length ≤
      (bitEncode b).length + (bitEncode l).length by omega
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit]
    exact (ih _).trans (by have := hg b a; omega)

private theorem rawGetD : PolyRaw fun p : List α × ℕ × α => p.1.getD p.2.1 p.2.2 := by
  have h := rawFold (f := fun p : α × α => p.2) PolyRaw.snd (by intro b a; dsimp; omega)
  refine ((PolyRaw.pair (PolyRaw.snd.comp PolyRaw.snd)
    ((PolyRaw.pair PolyRaw.fst (PolyRaw.snd.comp PolyRaw.fst)).comp
      PolyRaw.dropTakeOne)).comp h).congr fun ⟨l, i, d⟩ => ?_
  dsimp
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi, List.drop_eq_getElem_cons hi]; rfl
  · rw [List.getD_eq_default _ _ (by omega), List.drop_eq_nil_of_le (by omega)]; rfl

private def RawEq (α : Type) [BitstringEncoding α] [DecidableEq α] :=
  PolyRaw (fun p : α × α => decide (p.1 = p.2))

private theorem rawEqProd [DecidableEq α] [DecidableEq β] (ha : RawEq α) (hb : RawEq β) :
    RawEq (α × β) := by
  have hl : PolyRaw fun p : (α × β) × (α × β) => (p.1.1, p.2.1) :=
    PolyRaw.pair (PolyRaw.fst.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.fst)
  have hr : PolyRaw fun p : (α × β) × (α × β) => (p.1.2, p.2.2) :=
    PolyRaw.pair (PolyRaw.fst.comp PolyRaw.snd) (PolyRaw.snd.comp PolyRaw.snd)
  unfold RawEq at *
  exact (PolyRaw.boolOp (· && ·) (hl.comp ha) (hr.comp hb)).congr fun p => by
    simp [Prod.ext_iff]

private def scanIndex (p : (Bool × ℕ) × Bool) : Bool × ℕ :=
  if p.1.1 then p.1 else if p.2 then (true, p.1.2) else (false, p.1.2 + 1)

private theorem scanIndex_raw : PolyRaw scanIndex := by
  exact PolyRaw.ite (PolyRaw.fst.comp PolyRaw.fst) PolyRaw.fst
    (PolyRaw.ite PolyRaw.snd (PolyRaw.pair (PolyRaw.const true) (PolyRaw.fst.comp PolyRaw.snd))
      (PolyRaw.pair (PolyRaw.const false) ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.succ)))

private theorem rawIdxOf [DecidableEq α] (he : RawEq α) :
    PolyRaw fun p : List α × α => p.1.idxOf p.2 := by
  have hg : ∀ b a, (bitEncode (scanIndex (b, a))).length ≤
      (bitEncode b).length + (bitEncode a).length + 1 := by
    rintro ⟨b, n⟩ a
    have h := length_succBits (Computability.encodeNat n)
    rw [succBits_encodeNat] at h
    cases b <;> cases a <;>
      simp only [scanIndex, Bool.false_eq_true, ↓reduceIte, PolyRaw.encode_pair,
        PolyRaw.encode_bool, PolyRaw.encode_nat, List.length_append, length_delimit,
        List.length_cons, List.length_nil] <;> omega
  unfold RawEq at he
  have hm : PolyRaw fun p : List α × α => p.1.map fun x => decide (x = p.2) :=
    PolyRaw.listMap (f := fun p x => decide (x = p.2)) PolyRaw.fst
      ((PolyRaw.pair PolyRaw.snd (PolyRaw.fst.comp PolyRaw.snd)).comp he)
  refine (((PolyRaw.pair (PolyRaw.const (false, 0)) hm).comp (rawFold scanIndex_raw hg)).comp
    PolyRaw.snd).congr fun ⟨l, x⟩ => ?_
  have hs (n : ℕ) (b : Bool) :
      ((l.map fun y => decide (y = x)).foldl (fun s a => scanIndex (s, a)) (b, n)).2 =
        if b then n else n + l.idxOf x := by
    induction l generalizing b n with
    | nil => simp
    | cons y l ih =>
      rw [List.map_cons, List.foldl_cons]
      simp only [scanIndex] at ih
      cases b <;> by_cases h : y = x <;> simp [scanIndex, h, ih]
      omega
  simpa using hs 0 false

private theorem rawRangeLt : PolyRaw fun p : List ℕ × ℕ =>
    (List.range p.1.length).filter fun j => decide (j < p.2) :=
  rawFilter (p := fun p j => decide (j < p.2)) (PolyRaw.fst.comp PolyRaw.rangeLength)
    ((PolyRaw.pair PolyRaw.snd (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.natLt)

private theorem range_lt (k n : ℕ) (h : k ≤ n) :
    (List.range n).filter (fun j => decide (j < k)) = List.range k := by
  induction n, h using Nat.le_induction with
  | base => exact List.filter_eq_self.mpr fun _ hi => decide_eq_true (List.mem_range.mp hi)
  | succ n h ih => rw [List.range_succ, List.filter_append, ih]; simp [Nat.not_lt.mpr h]

private def nextAtom (p : ℕ × List ℕ) := p.2.getD p.1 p.2.length

private theorem nextAtom_raw :
    PolyRaw fun p : ℕ × List (List ℕ) => p.2.foldl (fun i t => nextAtom (i, t)) p.1 := by
  refine rawFold (f := nextAtom) ((PolyRaw.pair PolyRaw.snd (PolyRaw.pair PolyRaw.fst
    (PolyRaw.snd.comp PolyRaw.length))).comp rawGetD) fun i l => ?_
  have hn (n : ℕ) : (bitEncode n).length ≤ n := by
    rw [PolyRaw.encode_nat]
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [← succBits_encodeNat]; exact (length_succBits _).trans (by omega)
  have hm (x : ℕ) (hx : x ∈ l) : (bitEncode x).length ≤ (bitEncode l).length := by
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
    rw [PolyRaw.encode_append, PolyRaw.encode_cons, List.length_append, List.length_append,
      length_delimit]
    omega
  change (bitEncode (l.getD i l.length)).length ≤ _
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]; have := hm _ (List.getElem_mem hi); omega
  · rw [List.getD_eq_default _ _ (by omega)]
    have := (hn l.length).trans (PolyRaw.length_le_encode_list l)
    omega

private theorem rawWalk :
    PolyRaw fun t : List ℕ => walk (fun i => t.getD i t.length) 0 t.length := by
  have h : PolyRaw fun p : List ℕ × ℕ =>
      ((List.range p.1.length).filter fun j => decide (j < p.2)).map fun _ => p.1 :=
    PolyRaw.listMap (f := fun p _ => p.1) rawRangeLt (PolyRaw.fst.comp PolyRaw.fst)
  have ht := (PolyRaw.pair (PolyRaw.const 0) h).comp nextAtom_raw
  have hR : PolyRaw fun t : List ℕ => List.range (t.length + 1) :=
    (PolyRaw.cons (PolyRaw.const 0) PolyRaw.id).comp PolyRaw.rangeLength
  refine (PolyRaw.listMap (f := fun t i => (((List.range t.length).filter fun j =>
    decide (j < i)).map fun _ => t).foldl (fun a b => nextAtom (a, b)) 0) hR ht).congr fun t => ?_
  apply List.map_inj_left.mpr
  intro i hi
  rw [range_lt i _ (Nat.le_of_lt_succ (List.mem_range.mp hi)), List.foldl_map]
  exact (List.foldl_const (fun a => t.getD a t.length) 0 (List.range i)).trans (by simp)

private theorem rawRanked [DecidableEq α] {ρ : α → α} (he : RawEq α) (hr : PolyRaw ρ) :
    PolyRaw (ranked ρ) := by
  have ht : PolyRaw fun w : List α => w.map (fun x => dest w (ρ x)) :=
    PolyRaw.listMap (f := fun w x => dest w (ρ x)) PolyRaw.id
      (((PolyRaw.pair PolyRaw.fst (PolyRaw.snd.comp hr)).comp (rawIdxOf he)).comp PolyRaw.succ)
  have hp : PolyRaw (path ρ) := (ht.comp rawWalk).congr fun w => by
    simp only [List.length_map]; rfl
  have hR : PolyRaw fun w : List α => List.range (w.length + 1) :=
    (PolyRaw.append PolyRaw.rangeLength (PolyRaw.singleton PolyRaw.length)).congr fun w =>
      List.range_succ.symm
  exact PolyRaw.pair (PolyRaw.listMap (f := fun w i => (path ρ w).idxOf i) hR
    ((PolyRaw.pair (PolyRaw.fst.comp hp) PolyRaw.snd).comp (rawIdxOf PolyRaw.natEq)))
    (PolyRaw.natDiv PolyRaw.length (PolyRaw.const 3))

end

/-! ### Communicating triples

Each wire has a sending and a receiving triple. The words also contain local auxiliary
triples. A letter is an event and a position within that event. We keep the physical slots
in the local words and change the labels of three slots while the wire is pending.
-/

private abbrev Wire := ℕ × ℕ × ℕ
private abbrev Event := Wire × ℕ
private abbrev Letter := Event × ℕ
private abbrev Word := List Letter

private def send (x : Wire) : Event := (x, 0)
private def recv (x : Wire) : Event := (x, 1)
private def spin (x : Letter) : Letter := (x.1, if x.2 = 2 then 0 else x.2 + 1)
private def triple (e : Event) : Word := [(e, 0), (e, 1), (e, 2)]

private def Run3 {β : Type} (A B C D : List β) (x y z : β) :=
  A ++ x :: (B ++ y :: (C ++ z :: D))

private def Turn (e : Event) (w u : Word) : Prop :=
  ∃ A B C D x y z, w = Run3 A B C D x y z ∧ u = A ++ C ++ B ++ D ∧ x.1 = e ∧
    spin x = y ∧ spin y = z ∧ spin z = x

private theorem clears_cases {w : Word} (h : Clears spin w) :
    w = [] ∨ ∃ e u, Turn e w u ∧ Clears spin u := by
  cases h with
  | nil => exact .inl rfl
  | step A B C D x y z hxy hyz hzx h =>
    exact .inr ⟨x.1, _, ⟨A, B, C, D, x, y, z, rfl, rfl, rfl, hxy, hyz, hzx⟩, h⟩

private theorem Turn.clears {e : Event} {w u : Word} (h : Turn e w u)
    (hu : Clears spin u) : Clears spin w := by
  obtain ⟨A, B, C, D, x, y, z, rfl, rfl, _, hxy, hyz, hzx⟩ := h
  exact .step _ _ _ _ _ _ _ hxy hyz hzx hu

private theorem turn_abc (e : Event) (A B C D : Word) :
    Turn e (Run3 A B C D (e, 0) (e, 1) (e, 2)) (A ++ C ++ B ++ D) :=
  ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem turn_cab (e : Event) (A B C D : Word) :
    Turn e (Run3 A B C D (e, 2) (e, 0) (e, 1)) (A ++ C ++ B ++ D) :=
  ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem turn_form {e : Event} {w u : Word} (h : Turn e w u) :
    ∃ A B C D, u = A ++ C ++ B ++ D ∧
      (w = Run3 A B C D (e, 0) (e, 1) (e, 2) ∨
       w = Run3 A B C D (e, 1) (e, 2) (e, 0) ∨
       w = Run3 A B C D (e, 2) (e, 0) (e, 1)) := by
  obtain ⟨A, B, C, D, ⟨f, i⟩, _, _, rfl, rfl, rfl, rfl, rfl, he⟩ := h
  refine ⟨A, B, C, D, rfl, ?_⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    simp only [spin, Prod.mk.injEq] at he
    split_ifs at he <;> omega
  rcases hi with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private theorem first_cut {A A' S S' : List α} {x x' : α}
    (h : A ++ x :: S = A' ++ x' :: S') (hn : (A ++ x :: S).Nodup)
    (hx : x ∈ x' :: S') (hx' : x' ∈ x :: S) : A = A' ∧ x = x' ∧ S = S' := by
  have hl : x' ∉ A := fun ha => List.disjoint_of_nodup_append hn ha hx'
  have hr : x ∉ A' := fun ha => List.disjoint_of_nodup_append (h ▸ hn) ha hx
  rcases List.append_eq_append_iff.mp h with ⟨l, rfl, he⟩ | ⟨l, rfl, he⟩
  · cases l with
    | nil => simpa using he
    | cons y l =>
      obtain ⟨rfl, _⟩ := List.cons.inj (by exact he : x :: S = y :: (l ++ x' :: S'))
      simp at hr
  · cases l with
    | nil => simpa using he.symm
    | cons y l =>
      obtain ⟨rfl, _⟩ := List.cons.inj (by exact he : x' :: S' = y :: (l ++ x :: S))
      simp at hl

private theorem three_unique {A B C D A' B' C' D' : List α} {x y z x' y' z' : α}
    (h : Run3 A B C D x y z = Run3 A' B' C' D' x' y' z')
    (hn : (Run3 A B C D x y z).Nodup) (hp : [x, y, z].Perm [x', y', z']) :
    x = x' ∧ y = y' ∧ z = z' ∧ A = A' ∧ B = B' ∧ C = C' ∧ D = D' := by
  have hx := hp.mem_iff.mp (show x ∈ [x, y, z] by simp)
  have hx' := hp.mem_iff.mpr (show x' ∈ [x', y', z'] by simp)
  obtain ⟨rfl, rfl, h₁⟩ := first_cut h hn (by simp at hx ⊢; tauto) (by simp at hx' ⊢; tauto)
  have hp := hp.cons_inv
  have hy := hp.mem_iff.mp (show y ∈ [y, z] by simp)
  have hy' := hp.mem_iff.mpr (show y' ∈ [y', z'] by simp)
  have hn := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).2
  obtain ⟨rfl, rfl, h₂⟩ := first_cut h₁ hn (by simp at hy ⊢; tauto) (by simp at hy' ⊢; tauto)
  have hz : z = z' := by simpa using hp.cons_inv
  subst z'
  have hn := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).2
  obtain ⟨rfl, _, rfl⟩ := first_cut h₂ hn (by simp) (by simp)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem turn_witness {e : Event} {w u : Word} (h : Turn e w u) :
    ∃ A B C D x y z, w = Run3 A B C D x y z ∧ u = A ++ C ++ B ++ D ∧
      [x, y, z].Perm (triple e) ∧ spin x = y := by
  obtain ⟨A, B, C, D, rfl, h | h | h⟩ := turn_form h
  · exact ⟨A, B, C, D, _, _, _, h, rfl, .refl _, rfl⟩
  · exact ⟨A, B, C, D, _, _, _, h, rfl,
      ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))).symm, rfl⟩
  · exact ⟨A, B, C, D, _, _, _, h, rfl, (List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)), rfl⟩

private theorem Turn.unique {e : Event} {w u v : Word} (hn : w.Nodup)
    (h : Turn e w u) (h' : Turn e w v) : u = v := by
  obtain ⟨A, B, C, D, x, y, z, rfl, rfl, hp, _⟩ := turn_witness h
  obtain ⟨A', B', C', D', x', y', z', he, rfl, hp', _⟩ := turn_witness h'
  obtain ⟨_, _, _, rfl, rfl, rfl, rfl⟩ := three_unique he hn (hp.trans hp'.symm)
  rfl

private theorem backwards {e : Event} {w u : Word} {A B C D : Word} {x y z : Letter}
    (he : w = Run3 A B C D x y z) (hn : w.Nodup) (hp : [x, y, z].Perm (triple e))
    (hne : spin x ≠ y) (h : Turn e w u) : False := by
  obtain ⟨A', B', C', D', x', y', z', he', _, hp', hxy⟩ := turn_witness h
  subst w
  obtain ⟨rfl, rfl, _⟩ := three_unique he' hn (hp.trans hp'.symm)
  exact hne hxy

private theorem no_acb {e : Event} {w u : Word} {A B C D : Word}
    (he : w = Run3 A B C D (e, 0) (e, 2) (e, 1)) (hn : w.Nodup) (h : Turn e w u) : False :=
  backwards he hn (.cons _ (.swap _ _ _)) (by simp [spin]) h

private theorem no_bac {e : Event} {w u : Word} {A B C D : Word}
    (he : w = Run3 A B C D (e, 1) (e, 0) (e, 2)) (hn : w.Nodup) (h : Turn e w u) : False :=
  backwards he hn (.swap _ _ _) (by simp [spin]) h

private theorem no_cba {e : Event} {w u : Word} {A B C D : Word}
    (he : w = Run3 A B C D (e, 2) (e, 1) (e, 0)) (hn : w.Nodup) (h : Turn e w u) : False :=
  backwards he hn ((List.Perm.swap _ _ _).trans ((List.Perm.cons _ (.swap _ _ _)).trans
    (.swap _ _ _))) (by simp [spin]) h

private abbrev Pool := List Event

private def Paired (s : Pool) : Prop := ∀ x, send x ∈ s → recv x ∈ s

private def cross (s : Pool) (p : Letter) : Letter :=
  if send p.1.1 ∈ s then
    if p.1.2 = 0 then
      if p.2 = 1 then (recv p.1.1, 1) else if p.2 = 2 then (p.1, 1) else p
    else if p.1.2 = 1 ∧ p.2 = 1 then (send p.1.1, 2) else p
  else p

private theorem cross_cubed (s : Pool) (p : Letter) : cross s (cross s (cross s p)) = p := by
  obtain ⟨⟨x, k⟩, j⟩ := p
  by_cases hs : send x ∈ s
  · by_cases hk : k = 0
    · subst k
      by_cases hj : j = 1
      · subst j; simp [cross, recv, send] at hs ⊢; simp [hs]
      · by_cases hj' : j = 2
        · subst j; simp [cross, recv, send] at hs ⊢; simp [hs]
        · simp [cross, hs, hj, hj']
    · by_cases h : k = 1 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := h; simp [cross, recv, send] at hs ⊢; simp [hs]
      · simp [cross, hs, hk, h]
  · simp [cross, hs]

private theorem cross_nodup {s : Pool} {w : Word} (hw : w.Nodup) : (w.map (cross s)).Nodup :=
  hw.map fun x y h => by
    rw [← cross_cubed s x, ← cross_cubed s y, h]

private theorem mem_triples {s : Pool} {e : Event} {i : ℕ} :
    (e, i) ∈ s.flatMap triple ↔ e ∈ s ∧ (i = 0 ∨ i = 1 ∨ i = 2) := by
  simp only [List.mem_flatMap, triple, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [hx]
  · rintro ⟨he, h⟩; exact ⟨e, he, by simp [h]⟩

private theorem nodup_triples {s : Pool} (hn : s.Nodup) : (s.flatMap triple).Nodup := by
  induction s with
  | nil => simp
  | cons e s ih =>
    obtain ⟨he, hn⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨by simp [triple], ih hn, ?_⟩
    intro x hx y hy hxy
    subst y
    simp only [triple, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact he (mem_triples.mp hy).1

private theorem cross_closed {s : Pool} (hs : Paired s) {x : Letter}
    (hx : x ∈ s.flatMap triple) : cross s x ∈ s.flatMap triple := by
  obtain ⟨⟨a, k⟩, i⟩ := x
  obtain ⟨he, hi⟩ := mem_triples.mp hx
  unfold cross
  dsimp only
  split
  · rename_i ha
    split
    · split
      · exact mem_triples.mpr ⟨hs a ha, by simp⟩
      · split
        · exact mem_triples.mpr ⟨he, by simp⟩
        · exact hx
    · split
      · exact mem_triples.mpr ⟨ha, by simp⟩
      · exact hx
  · exact hx

private theorem cross_perm {s : Pool} {w : Word} (hs : Paired s) (hn : s.Nodup)
    (hw : w.Perm (s.flatMap triple)) : (w.map (cross s)).Perm (s.flatMap triple) := by
  refine (hw.map _).trans ?_
  exact (List.subperm_of_subset (cross_nodup (s := s) (nodup_triples hn)) (by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact cross_closed hs hx)).perm_of_length_le (by simp)

private theorem spin_closed {s : Pool} {w : Word} (hw : w.Perm (s.flatMap triple)) :
    ∀ p ∈ w, spin p ∈ w ∧ spin p ≠ p := by
  rintro ⟨e, i⟩ hi
  obtain ⟨he, h⟩ := mem_triples.mp (hw.mem_iff.mp hi)
  rw [hw.mem_iff, mem_triples]
  rcases h with rfl | rfl | rfl <;> simp [spin, he]

private def Ahead (x y z : Letter) (w : Word) : Prop :=
  ∃ A B D, w = A ++ x :: (B ++ y :: D) ∧ z ∉ B

private def Reversed (e : Event) (w : Word) : Prop :=
  ∃ A B C D x y z, w = Run3 A B C D x y z ∧ [x, y, z].Perm (triple e) ∧ spin x ≠ y

private def LocalMove (e : Event) (w v : Word) : Prop :=
  if e.2 = 0 then ∃ A B, w = A ++ triple e ++ B ∧ v = A ++ B else Turn e w v

private def Asleep (e : Event) (w : Word) : Prop :=
  if e.2 = 0 then Ahead (e, 2) (e, 0) (recv e.1, 1) w else Reversed e w

private def Shield (e : Event) (w : Word) : Prop :=
  e.2 = 1 → Ahead (e, 0) (e, 2) (send e.1, 1) w

private def OpenPort (e : Event) (s : Pool) : Prop := e.2 = 1 → send e.1 ∉ s

private theorem cross_fixed {s : Pool} {e : Event} (hk : e.2 ≠ 0) (ho : OpenPort e s)
    (i : ℕ) : cross s (e, i) = (e, i) := by
  unfold cross
  dsimp only
  split
  · rename_i h
    have hne : e.2 ≠ 1 := fun he => ho he h
    simp [hne]
  · rfl

private theorem no_sleeping {s : Pool} {e : Event} {w u : Word}
    (hp : w.Perm (s.flatMap triple)) (hn : (w.map (cross s)).Nodup)
    (he : e.2 = 1) (hs : send e.1 ∈ s) (hd : Shield e w) (ht : Turn e (w.map (cross s)) u) :
    False := by
  obtain ⟨x, j⟩ := e
  change j = 1 at he; subst j
  change send x ∈ s at hs
  obtain ⟨A, B, D, rfl, hb⟩ := hd rfl
  have hm := hp.mem_iff.mpr ((mem_triples (e := send x) (i := 1)).mpr ⟨hs, by simp⟩)
  have ha : cross s ((x, 1), 0) = ((x, 1), 0) := by simp [cross]
  have hc : cross s ((x, 1), 2) = ((x, 1), 2) := by simp [cross]
  have hm' : cross s (send x, 1) = ((x, 1), 1) := by
    change (x, 0) ∈ s at hs; simp [cross, send, recv, hs]
  change (send x, 1) ∉ B at hb
  have : (send x, 1) ∈ A ∨ (send x, 1) ∈ D := by
    simpa only [List.mem_append, List.mem_cons, Prod.mk.injEq, hb, false_or, or_false,
      and_false, Nat.one_ne_zero, show (1 : ℕ) ≠ 2 by decide] using hm
  rcases this with h | h
  · obtain ⟨P, Q, rfl⟩ := List.append_of_mem h
    apply no_bac (A := P.map (cross s)) (B := Q.map (cross s)) (C := B.map (cross s))
      (D := D.map (cross s)) _ hn ht
    simp [Run3, ha, hc, hm']
  · obtain ⟨P, Q, rfl⟩ := List.append_of_mem h
    apply no_acb (A := A.map (cross s)) (B := B.map (cross s)) (C := P.map (cross s))
      (D := Q.map (cross s)) _ hn ht
    simp [Run3, ha, hc, hm']

private theorem no_back_send {s : Pool} {x : Wire} {w u : Word}
    (hs : send x ∈ s) (hr : recv x ∈ s) (hp : w.Perm (s.flatMap triple))
    (hn : (w.map (cross s)).Nodup) (hd : Ahead (send x, 2) (send x, 0) (recv x, 1) w)
    (ht : Turn (send x) (w.map (cross s)) u) : False := by
  obtain ⟨A, B, D, rfl, hb⟩ := hd
  have hm := hp.mem_iff.mpr ((mem_triples (e := recv x) (i := 1)).mpr ⟨hr, by simp⟩)
  have ha : cross s (send x, 0) = (send x, 0) := by simp [cross, send]
  have hc : cross s (send x, 2) = (send x, 1) := by
    change (x, 0) ∈ s at hs; simp [cross, send, hs]
  have hm' : cross s (recv x, 1) = (send x, 2) := by
    change (x, 0) ∈ s at hs; simp [cross, send, recv, hs]
  have : (recv x, 1) ∈ A ∨ (recv x, 1) ∈ D := by
    simpa only [List.mem_append, List.mem_cons, Prod.mk.injEq, hb, false_or, or_false,
      and_false, Nat.one_ne_zero, show (1 : ℕ) ≠ 2 by decide] using hm
  rcases this with h | h
  · obtain ⟨P, Q, rfl⟩ := List.append_of_mem h
    apply no_cba (A := P.map (cross s)) (B := Q.map (cross s)) (C := B.map (cross s))
      (D := D.map (cross s)) _ hn ht
    simp [Run3, ha, hc, hm']
  · obtain ⟨P, Q, rfl⟩ := List.append_of_mem h
    apply no_bac (A := A.map (cross s)) (B := B.map (cross s)) (C := P.map (cross s))
      (D := Q.map (cross s)) _ hn ht
    simp [Run3, ha, hc, hm']

private theorem remove_event {s t : Pool} {e : Event} (hn : s.Nodup) (hp : Paired s)
    (he : s.Perm (e :: t)) (ho : OpenPort e s) : t.Nodup ∧ Paired t := by
  have ht := (List.nodup_cons.mp (he.nodup_iff.mp hn)).2
  refine ⟨ht, fun x hx => ?_⟩
  have h := he.mem_iff.mpr (List.mem_cons_of_mem _ hx)
  rcases List.mem_cons.mp (he.mem_iff.mp (hp x h)) with rfl | hr
  · exact (ho rfl h).elim
  · exact hr

private theorem cross_remove {s t : Pool} {e : Event} (he : s.Perm (e :: t))
    (hk : e.2 ≠ 0) : cross s = cross t := by
  ext p : 1
  have hn : send p.1.1 ≠ e := fun h => hk (congrArg Prod.snd h.symm)
  simp [cross, he.mem_iff, hn]

private theorem cross_other {s t : Pool} {x : Wire} (he : s.Perm (send x :: t))
    {v : Word} (hv : v.Perm (t.flatMap triple)) (hn : send x ∉ t)
    {p : Letter} (hp : p ∈ v) (hz : p ≠ (recv x, 1)) : cross s p = cross t p := by
  obtain ⟨⟨y, k⟩, i⟩ := p
  by_cases h : y = x
  · subst y
    have hk : k ≠ 0 := by
      rintro rfl; exact hn (mem_triples.mp (hv.mem_iff.mp hp)).1
    have hi : ¬ (k = 1 ∧ i = 1) := by rintro ⟨rfl, rfl⟩; exact hz rfl
    simp [cross, hk, hi]
  · have hne : send y ≠ send x := by simp [send, h]
    simp [cross, he.mem_iff, hne]

private theorem halves_not_mem {L R : List α} {a : α} (h : (L ++ a :: R).Nodup) :
    a ∉ L ∧ a ∉ R :=
  ⟨fun ha => List.disjoint_of_nodup_append h ha (by simp),
    (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1⟩

private theorem send_turn {s t : Pool} {x : Wire} {A D : Word} (hn : s.Nodup)
    (hp : Paired s) (he : s.Perm (send x :: t)) (hv : (A ++ D).Perm (t.flatMap triple)) :
    Turn (send x) ((A ++ triple (send x) ++ D).map (cross s)) ((A ++ D).map (cross t)) := by
  have hs : send x ∈ s := he.mem_iff.mpr (by simp)
  obtain ⟨hne, ht⟩ := List.nodup_cons.mp (he.nodup_iff.mp hn)
  have hr : recv x ∈ t := by
    have h := he.mem_iff.mp (hp x hs)
    simpa [recv, send] using h
  have hm := hv.mem_iff.mpr ((mem_triples (e := recv x) (i := 1)).mpr ⟨hr, by simp⟩)
  have hnd := hv.nodup_iff.mpr (nodup_triples ht)
  have eq (L : Word) (h : L ⊆ A ++ D) (hz : (recv x, 1) ∉ L) :
      L.map (cross s) = L.map (cross t) :=
    List.map_inj_left.mpr fun p hL => cross_other he hv hne (h hL) (by rintro rfl; exact hz hL)
  have hx : cross s (recv x, 1) = (send x, 2) := by
    change (x, 0) ∈ s at hs; simp [cross, send, recv, hs]
  have hy : cross t (recv x, 1) = (recv x, 1) := by
    change (x, 0) ∉ t at hne; simp [cross, send, recv, hne]
  have hw : (triple (send x)).map (cross s) = [(send x, 0), (recv x, 1), (send x, 1)] := by
    change (x, 0) ∈ s at hs; simp [triple, cross, send, recv, hs]
  rcases List.mem_append.mp hm with ha | hd
  · obtain ⟨P, Q, rfl⟩ := List.append_of_mem ha
    rw [List.append_assoc, List.cons_append] at hnd
    obtain ⟨hP, hQD⟩ := halves_not_mem hnd
    simp only [List.mem_append, not_or] at hQD
    have h1 := eq P (by intro a h; simp [h]) hP
    have h2 := eq Q (by intro a h; simp [h]) hQD.1
    have h3 := eq D (by intro a h; simp [h]) hQD.2
    simpa only [List.map_append, List.map_cons, hw, hx, hy, h1, h2, h3, Run3,
      List.append_assoc, List.cons_append, List.nil_append] using
      turn_cab (send x) (P.map (cross t)) (Q.map (cross t)) [(recv x, 1)] (D.map (cross t))
  · obtain ⟨P, Q, rfl⟩ := List.append_of_mem hd
    rw [← List.append_assoc] at hnd
    obtain ⟨hAP, hQ⟩ := halves_not_mem hnd
    simp only [List.mem_append, not_or] at hAP
    have h1 := eq A (by intro a h; simp [h]) hAP.1
    have h2 := eq P (by intro a h; simp [h]) hAP.2
    have h3 := eq Q (by intro a h; simp [h]) hQ
    simpa only [List.map_append, List.map_cons, hw, hx, hy, h1, h2, h3, Run3,
      List.append_assoc, List.cons_append, List.nil_append] using
      turn_abc (send x) (A.map (cross t)) [(recv x, 1)] (P.map (cross t)) (Q.map (cross t))

private theorem cross_turn {s t : Pool} {e : Event} {w v : Word} (hn : s.Nodup)
    (hp : Paired s) (he : s.Perm (e :: t)) (hv : v.Perm (t.flatMap triple)) (ho : OpenPort e s)
    (h : LocalMove e w v) : Turn e (w.map (cross s)) (v.map (cross t)) := by
  unfold LocalMove at h
  split at h
  · rename_i hk
    obtain ⟨x, k⟩ := e
    change k = 0 at hk; subst k
    obtain ⟨A, D, rfl, rfl⟩ := h
    exact send_turn hn hp he hv
  · rename_i hk
    rw [← cross_remove he hk]
    obtain ⟨A, B, C, D, rfl, h | h | h⟩ := turn_form h <;> rw [h] <;>
      simp only [Run3, List.map_append, List.map_cons, cross_fixed hk ho] <;>
      exact ⟨A.map (cross s), B.map (cross s), C.map (cross s), D.map (cross s),
        _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem cross_asleep {s : Pool} {e : Event} {w u : Word} (he : e ∈ s)
    (hp : Paired s) (hw : w.Perm (s.flatMap triple)) (hn : (w.map (cross s)).Nodup)
    (ho : OpenPort e s) (h : Asleep e w) (ht : Turn e (w.map (cross s)) u) : False := by
  unfold Asleep at h
  split at h
  · rename_i hk
    obtain ⟨x, k⟩ := e
    change k = 0 at hk; subst k
    exact no_back_send he (hp x he) hw hn h ht
  · rename_i hk
    obtain ⟨A, B, C, D, x, y, z, rfl, hperm, hne⟩ := h
    have hfix (p : Letter) (h : p ∈ [x, y, z]) : cross s p = p := by
      have hm := hperm.mem_iff.mp h
      simp only [triple, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> exact cross_fixed hk ho _
    refine backwards (A := A.map (cross s)) (B := B.map (cross s)) (C := C.map (cross s))
      (D := D.map (cross s)) ?_ hn hperm hne ht
    simp [Run3, hfix x (by simp), hfix y (by simp), hfix z (by simp)]

private theorem LocalMove.frame {e : Event} {w v : Word} (h : LocalMove e w v) (L R : Word) :
    LocalMove e (L ++ w ++ R) (L ++ v ++ R) := by
  unfold LocalMove at *
  split at h <;> rename_i hk <;> simp only [hk, ↓reduceIte]
  · obtain ⟨A, D, rfl, rfl⟩ := h
    exact ⟨L ++ A, D ++ R, by simp, by simp⟩
  · obtain ⟨A, B, C, D, x, y, z, rfl, rfl, he, hxy, hyz, hzx⟩ := h
    exact ⟨L ++ A, B, C, D ++ R, x, y, z, by simp [Run3], by simp, he, hxy, hyz, hzx⟩

private theorem Ahead.frame {x y z : Letter} {w : Word} (h : Ahead x y z w) (L R : Word) :
    Ahead x y z (L ++ w ++ R) := by
  obtain ⟨A, B, D, rfl, h⟩ := h
  exact ⟨L ++ A, B, D ++ R, by simp, h⟩

private theorem Asleep.frame {e : Event} {w : Word} (h : Asleep e w) (L R : Word) :
    Asleep e (L ++ w ++ R) := by
  unfold Asleep at *
  split at h <;> rename_i hk <;> simp only [hk, ↓reduceIte]
  · exact h.frame L R
  · obtain ⟨A, B, C, D, x, y, z, rfl, hp, he⟩ := h
    exact ⟨L ++ A, B, C, D ++ R, x, y, z, by simp [Run3], hp, he⟩

/-! ### Invariants for composing gates

A local state consists of its remaining events and its slot word. For safety we allow
receives even when their matching send is pending. For progress we supply a time for
each send. A local plan need only produce a move below the earliest pending deadline.
-/

private abbrev Signals := Wire → Prop
private abbrev Clock := Wire → ℕ
private abbrev Inv := Pool → Word → Prop

private def Fits (p s : Pool) (X : Signals) : Prop :=
  (∀ x, send x ∈ s → ¬ X x) ∧ (∀ e ∈ p, e.2 ≤ 1 → e ∉ s → X e.1)

private def CanMove (I : Inv) (s : Pool) (w : Word) (e : Event) : Prop :=
  ∃ t v, s.Perm (e :: t) ∧ LocalMove e w v ∧ I t v

private def Safe (p : Pool) (w : Word) (P : Signals → Prop) : Prop :=
  ∃ I : Inv, I p w ∧ ∀ s v, I s v → s ⊆ p ∧ v.Perm (s.flatMap triple) ∧
    (∀ X, Fits p s X → P X) ∧
    ∀ e ∈ s, Shield e v ∧ (Asleep e v ∨ CanMove I s v e)

private def Due (τ : Clock) (s : Pool) : Option ℕ → Prop
  | none => s ≠ []
  | some k => ∃ x, send x ∈ s ∧ τ x ≤ k

private def InTime (τ : Clock) (e : Event) (b : Option ℕ) : Prop :=
  e.2 = 1 → ∀ k, b = some k → τ e.1 < k

private def Live (p : Pool) (w : Word) (τ : Clock) : Prop :=
  ∃ I : Inv, I p w ∧ ∀ s v, I s v → v.Perm (s.flatMap triple) ∧
    ∀ b, Due τ s b → ∃ e, InTime τ e b ∧ CanMove I s v e

private def joinInv (I J : Inv) : Inv := fun s w =>
  ∃ a b u v, s = a ++ b ∧ w = u ++ v ∧ I a u ∧ J b v

private theorem CanMove.left {I J : Inv} {a b : Pool} {u v : Word} {e : Event}
    (h : CanMove I a u e) (hv : J b v) : CanMove (joinInv I J) (a ++ b) (u ++ v) e := by
  obtain ⟨t, z, hp, hm, ht⟩ := h
  refine ⟨t ++ b, z ++ v, hp.append_right _, ?_, t, b, z, v, rfl, rfl, ht, hv⟩
  simpa using hm.frame [] v

private theorem CanMove.right {I J : Inv} {a b : Pool} {u v : Word} {e : Event}
    (h : CanMove J b v e) (hu : I a u) : CanMove (joinInv I J) (a ++ b) (u ++ v) e := by
  obtain ⟨t, z, hp, hm, ht⟩ := h
  refine ⟨a ++ t, u ++ z, (hp.append_left _).trans List.perm_middle, ?_,
    a, t, u, z, rfl, rfl, hu, ht⟩
  simpa using hm.frame u []

private theorem Safe.append {p q : Pool} {u v : Word} {P Q : Signals → Prop}
    (hu : Safe p u P) (hv : Safe q v Q) (hd : p.Disjoint q) :
    Safe (p ++ q) (u ++ v) (fun X => P X ∧ Q X) := by
  obtain ⟨I, hi, hI⟩ := hu
  obtain ⟨J, hj, hJ⟩ := hv
  refine ⟨joinInv I J, ⟨p, q, u, v, rfl, rfl, hi, hj⟩, ?_⟩
  rintro _ _ ⟨a, b, l, r, rfl, rfl, ha, hb⟩
  obtain ⟨hsub, hl, hP, hl'⟩ := hI a l ha
  obtain ⟨hsub', hr, hQ, hr'⟩ := hJ b r hb
  refine ⟨fun _ h => List.mem_append.mpr ((List.mem_append.mp h).imp (@hsub _) (@hsub' _)),
    by rw [List.flatMap_append]; exact hl.append hr, ?_, ?_⟩
  · rintro X ⟨hX, hX'⟩
    constructor
    · apply hP X
      refine ⟨fun x h => hX x (List.mem_append_left _ h), fun e he hk hn => ?_⟩
      exact hX' e (List.mem_append_left _ he) hk (fun h =>
        (List.mem_append.mp h).elim hn (fun h => hd he (hsub' h)))
    · apply hQ X
      refine ⟨fun x h => hX x (List.mem_append_right _ h), fun e he hk hn => ?_⟩
      exact hX' e (List.mem_append_right _ he) hk (fun h =>
        (List.mem_append.mp h).elim (fun h => hd (hsub h) he) hn)
  · intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨hs, hm⟩ := hl' e h
      refine ⟨fun h => by simpa using (hs h).frame [] r,
        hm.imp (fun h => by simpa using h.frame [] r) (fun h => h.left hb)⟩
    · obtain ⟨hs, hm⟩ := hr' e h
      refine ⟨fun h => by simpa using (hs h).frame l [],
        hm.imp (fun h => by simpa using h.frame l []) (fun h => h.right ha)⟩

private theorem Live.append {p q : Pool} {u v : Word} {τ : Clock}
    (hu : Live p u τ) (hv : Live q v τ) : Live (p ++ q) (u ++ v) τ := by
  obtain ⟨I, hi, hI⟩ := hu
  obtain ⟨J, hj, hJ⟩ := hv
  refine ⟨joinInv I J, ⟨p, q, u, v, rfl, rfl, hi, hj⟩, ?_⟩
  rintro _ _ ⟨a, b, l, r, rfl, rfl, ha, hb⟩
  obtain ⟨hl, hl'⟩ := hI a l ha
  obtain ⟨hr, hr'⟩ := hJ b r hb
  refine ⟨by rw [List.flatMap_append]; exact hl.append hr, fun k hk => ?_⟩
  have h : Due τ a k ∨ Due τ b k := by
    cases k with
    | none =>
      by_cases ha : a = []
      · exact .inr (fun hb => hk (by rw [ha, hb]; rfl))
      · exact .inl ha
    | some n =>
      obtain ⟨x, hx, hn⟩ := hk
      rcases List.mem_append.mp hx with h | h
      · exact .inl ⟨x, h, hn⟩
      · exact .inr ⟨x, h, hn⟩
  rcases h with h | h
  · obtain ⟨e, he, hm⟩ := hl' k h
    exact ⟨e, he, hm.left hb⟩
  · obtain ⟨e, he, hm⟩ := hr' k h
    exact ⟨e, he, hm.right ha⟩

private theorem deadline {τ : Clock} {s : Pool} (hs : s ≠ []) :
    ∃ b, Due τ s b ∧ ∀ e, InTime τ e b → OpenPort e s := by
  classical
  by_cases h : ∃ k, ∃ x, send x ∈ s ∧ τ x ≤ k
  · refine ⟨some (Nat.find h), Nat.find_spec h, fun e he hi hm => ?_⟩
    exact (he hi _ rfl).not_ge (Nat.find_min' h ⟨e.1, hm, le_rfl⟩)
  · exact ⟨none, hs, fun e _ _ hm => h ⟨_, e.1, hm, le_rfl⟩⟩

private theorem Live.clears {p : Pool} {w : Word} {τ : Clock} (h : Live p w τ)
    (hn : p.Nodup) (hp : Paired p) : Clears spin (w.map (cross p)) := by
  obtain ⟨I, hi, hI⟩ := h
  suffices ∀ (n : ℕ) (s : Pool) (v : Word), s.length = n → I s v → s.Nodup → Paired s →
      Clears spin (v.map (cross s)) from this _ p w rfl hi hn hp
  intro n
  induction n with
  | zero =>
    intro s v hlen hv _ _
    rw [List.length_eq_zero_iff.mp hlen] at hv ⊢
    have h := (hI _ _ hv).1
    have : v = [] := by simpa using h
    rw [this, List.map_nil]; exact .nil
  | succ n ih =>
    intro s v hlen hv hn hp
    obtain ⟨b, hd, ho⟩ := deadline (τ := τ) (s := s) (by rintro rfl; simp at hlen)
    obtain ⟨e, he, t, z, hperm, hm, ht⟩ := (hI s v hv).2 b hd
    obtain ⟨hn', hp'⟩ := remove_event hn hp hperm (ho e he)
    apply (cross_turn hn hp hperm (hI _ _ ht).1 (ho e he) hm).clears
    have htlen := hperm.length_eq
    simp only [List.length_cons] at htlen
    exact ih t z (by omega) ht hn' hp'

private def sent (s : Pool) : Signals := fun x => send x ∉ s

private theorem fits_sent (p : Pool) {s : Pool} (hp : Paired s) : Fits p s (sent s) := by
  refine ⟨fun _ h hn => hn h, ?_⟩
  rintro ⟨x, k⟩ _ (hk : k ≤ 1) hne h
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact hne h
  · exact hne (hp x h)

/-- The sets of signals just before and just after any specified send both satisfy the
rules. These are prefixes of the actual elimination; they need not be chosen in advance. -/
private theorem Safe.boundary {p : Pool} {w : Word} {P : Signals → Prop} (h : Safe p w P)
    (hn : p.Nodup) (hp : Paired p) (hc : Clears spin (w.map (cross p)))
    {x : Wire} (hx : send x ∈ p) : ∃ X, P X ∧ ¬ X x ∧ P (fun y => y = x ∨ X y) := by
  obtain ⟨I, hi, hI⟩ := h
  suffices ∀ (n : ℕ) (s : Pool) (v : Word), s.length = n → I s v → s.Nodup → Paired s →
      Clears spin (v.map (cross s)) → send x ∈ s → ∃ X, P X ∧ ¬ X x ∧ P (fun y => y = x ∨ X y)
    from this _ p w rfl hi hn hp hc hx
  intro n
  induction n with
  | zero =>
    intro s _ hlen _ _ _ _ hx
    simp [List.length_eq_zero_iff.mp hlen] at hx
  | succ n ih =>
    intro s v hlen hv hn hp hc hx
    obtain ⟨_, hw, hP, hcase⟩ := hI _ _ hv
    have hm := cross_perm hp hn hw
    have hnd := hm.nodup_iff.mpr (nodup_triples hn)
    rcases clears_cases hc with he | ⟨e, u, hturn, hu⟩
    · have hem := hm.mem_iff.mpr ((mem_triples (e := send x) (i := 0)).mpr ⟨hx, by simp⟩)
      simp [he] at hem
    have he : e ∈ s := by
      obtain ⟨A, B, C, D, _, _, _, h, _, hperm, _⟩ := turn_witness hturn
      have hem := hperm.mem_iff.mpr (show (e, 0) ∈ triple e by simp [triple])
      refine (mem_triples.mp (hm.mem_iff.mp (show (e, 0) ∈ v.map (cross s) from ?_))).1
      rw [h]
      simp only [Run3, List.mem_append, List.mem_cons, List.not_mem_nil] at hem ⊢; tauto
    obtain ⟨hs, hm'⟩ := hcase e he
    have ho : OpenPort e s := fun hk hsend => no_sleeping hw hnd hk hsend hs hturn
    rcases hm' with hsl | ⟨t, z, hperm, hmove, ht⟩
    · exact (cross_asleep he hp hw hnd ho hsl hturn).elim
    obtain ⟨hn', hp'⟩ := remove_event hn hp hperm ho
    obtain ⟨_, hz, hP', _⟩ := hI _ _ ht
    by_cases hex : e = send x
    · subst e
      have heq : (fun y => y = x ∨ sent s y) = sent t := by
        funext y
        by_cases hy : y = x
        · subst y
          have hne := (List.nodup_cons.mp (hperm.nodup_iff.mp hn)).1
          simp [sent, hne]
        · have hne : send y ≠ send x := by simp [send, hy]
          simp [sent, hy, hperm.mem_iff, hne]
      exact ⟨sent s, hP _ (fits_sent _ hp), fun h => h hx, heq.symm ▸ hP' _ (fits_sent _ hp')⟩
    · have hres := hturn.unique hnd (cross_turn hn hp hperm hz ho hmove)
      have hx' := (List.mem_cons.mp (hperm.mem_iff.mp hx)).resolve_left (Ne.symm hex)
      exact ih t z (by have := hperm.length_eq; simp only [List.length_cons] at this; omega)
        ht hn' hp' (hres ▸ hu) hx'

/-! ### Checking the finite gate tables

The local number `3 * i + j` denotes position `j` of event `i`. The checker cuts at
the three occurrences of `i` and compares the reconstruction with the entire input
word. Thus correctness does not depend on the implementation of the parser.
-/

private inductive Order3 where
  | abc | acb | bac | bca | cab | cba
  deriving DecidableEq

private def Order3.phases : Order3 → ℕ × ℕ × ℕ
  | .abc => (0, 1, 2)
  | .acb => (0, 2, 1)
  | .bac => (1, 0, 2)
  | .bca => (1, 2, 0)
  | .cab => (2, 0, 1)
  | .cba => (2, 1, 0)

private def Order3.ascending : Order3 → Bool
  | .abc | .acb | .bac => true
  | _ => false

private def Order3.forward : Order3 → Bool
  | .abc | .bca | .cab => true
  | _ => false

private structure Pieces where
  ord : Order3
  a : List ℕ
  b : List ℕ
  c : List ℕ
  d : List ℕ

private def Pieces.before (q : Pieces) (i : ℕ) := Run3 q.a q.b q.c q.d
  (3 * i + q.ord.phases.1) (3 * i + q.ord.phases.2.1) (3 * i + q.ord.phases.2.2)

private def Pieces.after (q : Pieces) := q.a ++ q.c ++ q.b ++ q.d

private def Pieces.ok (q : Pieces) (k : ℕ) : Bool :=
  if k = 0 then !q.ord.ascending || (decide (q.ord = .abc) && q.b.isEmpty && q.c.isEmpty)
  else if k = 1 then q.ord.ascending else true

private def Pieces.ready (q : Pieces) (k : ℕ) : Bool :=
  if k = 0 then q.ord.ascending else q.ord.forward

private def chop (i : ℕ) (w : List ℕ) : List ℕ × ℕ × List ℕ :=
  let before := w.takeWhile fun j => j / 3 != i
  let rest := w.drop before.length
  (before, rest.headD 0 % 3, rest.tail)

private def readCut (i : ℕ) (w : List ℕ) : Pieces :=
  let p := chop i w
  let q := chop i p.2.2
  let r := chop i q.2.2
  let order := match p.2.1, q.2.1 with
    | 0, 1 => Order3.abc
    | 0, _ => .acb
    | 1, 0 => .bac
    | 1, _ => .bca
    | 2, 0 => .cab
    | _, _ => .cba
  ⟨order, p.1, q.1, r.1, r.2.2⟩

private abbrev Labels := ℕ → Event
private def label (f : Labels) (n : ℕ) : Letter := (f (n / 3), n % 3)

private theorem label_pos (f : Labels) (i j : ℕ) (hj : j < 3) :
    label f (3 * i + j) = (f i, j) := by
  unfold label
  congr 1
  · congr 1; omega
  · omega

private theorem before_map (f : Labels) (q : Pieces) (i : ℕ) :
    (q.before i).map (label f) = Run3 (q.a.map (label f)) (q.b.map (label f))
      (q.c.map (label f)) (q.d.map (label f)) (f i, q.ord.phases.1)
        (f i, q.ord.phases.2.1) (f i, q.ord.phases.2.2) := by
  simp only [Pieces.before, Run3, List.map_append, List.map_cons]
  rw [label_pos _ _ _ (by cases q.ord <;> decide), label_pos _ _ _ (by cases q.ord <;> decide),
    label_pos _ _ _ (by cases q.ord <;> decide)]

private theorem ahead_left {A B C D : Word} {x y z t : Letter}
    (hn : t ∉ Run3 A B C D x y z) : Ahead x y t (Run3 A B C D x y z) := by
  exact ⟨A, B, C ++ z :: D, rfl, fun h => hn (by simp [Run3, h])⟩

private theorem ahead_outer {A B C D : Word} {x y z t : Letter}
    (hn : t ∉ Run3 A B C D x y z) : Ahead x z t (Run3 A B C D x y z) := by
  refine ⟨A, B ++ y :: C, D, by simp [Run3], ?_⟩
  simp only [Run3, List.mem_append, List.mem_cons] at hn ⊢; tauto

private theorem ahead_right {A B C D : Word} {x y z t : Letter}
    (hn : t ∉ Run3 A B C D x y z) : Ahead y z t (Run3 A B C D x y z) := by
  exact ⟨A ++ x :: B, C, D, by simp [Run3], fun h => hn (by simp [Run3, h])⟩

private def Separate (p : Pool) : Prop := ∀ x, send x ∈ p → recv x ∉ p

private theorem inspect_cut {f : Labels} {i : ℕ} {q : Pieces} {p : Pool} (hi : f i ∈ p)
    (hs : Separate p) (hsub : (q.before i).map (label f) ⊆ p.flatMap triple)
    (hok : q.ok (f i).2) :
    Shield (f i) ((q.before i).map (label f)) ∧
    (q.ready (f i).2 = true → LocalMove (f i) ((q.before i).map (label f))
      (q.after.map (label f))) ∧
    (q.ready (f i).2 = false → Asleep (f i) ((q.before i).map (label f))) := by
  rw [before_map] at hsub ⊢
  obtain ⟨o, a, b, c, d⟩ := q
  generalize f i = e at hi hok hsub ⊢
  obtain ⟨x, k⟩ := e
  dsimp only [Pieces.after, List.map_append, Shield, LocalMove, Asleep] at *
  by_cases hk : k = 0
  · subst k
    have hne := fun h => hs x hi (mem_triples.mp (hsub (show (recv x, 1) ∈ _ from h))).1
    refine ⟨by simp, ?_⟩
    cases o <;> simp only [Pieces.ok, Pieces.ready, Order3.ascending, Order3.phases,
      ↓reduceIte, Bool.not_true, Bool.not_false, reduceCtorEq, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.and_eq_true,
      List.isEmpty_iff, Bool.false_eq_true, Bool.true_eq_false, true_implies, false_implies,
      and_true, true_and] at hok hne ⊢
    · obtain ⟨rfl, rfl⟩ := hok
      exact ⟨a.map (label f), d.map (label f), by simp [Run3, triple], by simp⟩
    · exact ahead_right hne
    · exact ahead_left hne
    · exact ahead_outer hne
  · constructor
    · intro hk'
      subst k
      have hne := fun h => hs x (mem_triples.mp (hsub (show (send x, 1) ∈ _ from h))).1 hi
      cases o <;> simp only [Pieces.ok, Order3.ascending, Order3.phases, Nat.one_ne_zero,
        ↓reduceIte, Bool.false_eq_true] at hok hne ⊢
      · exact ahead_outer hne
      · exact ahead_left hne
      · exact ahead_right hne
    · cases o <;> simp only [List.map_append, Pieces.ready, hk, ↓reduceIte, Order3.forward,
        Order3.phases,
        Bool.false_eq_true, Bool.true_eq_false, true_implies, false_implies, and_true, true_and]
      · exact turn_abc _ _ _ _ _
      · exact ⟨_, _, _, _, _, _, _, rfl, .cons _ (.swap _ _ _), by simp [spin]⟩
      · exact ⟨_, _, _, _, _, _, _, rfl, .swap _ _ _, by simp [spin]⟩
      · exact ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact turn_cab _ _ _ _ _
      · exact ⟨_, _, _, _, _, _, _, rfl, (List.Perm.swap _ _ _).trans
          ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)), by simp [spin]⟩

private def slots (i : ℕ) : List ℕ := [3 * i, 3 * i + 1, 3 * i + 2]

private theorem map_slots (f : Labels) (i : ℕ) :
    (slots i).map (label f) = triple (f i) := by
  have h0 := label_pos f i 0 (by decide)
  rw [Nat.add_zero] at h0
  simp only [slots, triple, List.map_cons, List.map_nil, h0, label_pos f i 1 (by decide),
    label_pos f i 2 (by decide)]

private theorem perm_slots {s w : List ℕ} (h : w.Perm (s.flatMap slots)) (f : Labels) :
    (w.map (label f)).Perm ((s.map f).flatMap triple) := by
  have hm : (s.flatMap slots).map (label f) = (s.map f).flatMap triple := by
    clear h
    induction s with
    | nil => rfl
    | cons i s ih => rw [List.flatMap_cons, List.map_append, map_slots, ih,
        List.map_cons, List.flatMap_cons]
  exact hm ▸ h.map (label f)

private structure Table where
  n : ℕ
  kind : ℕ → ℕ
  word : List ℕ
  rule : List ℕ → Bool

private def Table.start (g : Table) := List.range g.n

private def Table.check (g : Table) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | n + 1, s, w => g.rule s && decide (w.Perm (s.flatMap slots)) && s.all fun i =>
      let q := readCut i w
      decide (w = q.before i) && q.ok (g.kind i) &&
        (!q.ready (g.kind i) || g.check n (s.erase i) q.after)

private def Table.plan (g : Table) (s w : List ℕ) : List ℕ → Bool
  | [] => s.isEmpty
  | i :: is => decide (i ∈ s) && (readCut i w).ready (g.kind i) &&
      g.plan (s.erase i) (readCut i w).after is

private def TablesMatch (g : Table) (f : Labels) : Prop :=
  ∀ i ∈ g.start, (f i).2 = g.kind i

private def tableInv (g : Table) (f : Labels) : Inv := fun p v =>
  ∃ n s w, s ⊆ g.start ∧ g.check n s w ∧ p = s.map f ∧ v = w.map (label f)

private theorem table_step {g : Table} {f : Labels} (hf : TablesMatch g f)
    (hd : Separate (g.start.map f)) {n : ℕ} {s w : List ℕ} (hs : s ⊆ g.start)
    (h : g.check n s w) :
    g.rule s ∧ (w.map (label f)).Perm ((s.map f).flatMap triple) ∧
      ∀ i ∈ s, Shield (f i) (w.map (label f)) ∧
      (Asleep (f i) (w.map (label f)) ∨ CanMove (tableInv g f) (s.map f) (w.map (label f)) (f i)) ∧
      ((readCut i w).ready (g.kind i) → LocalMove (f i) (w.map (label f))
        ((readCut i w).after.map (label f)) ∧ g.check (n - 1) (s.erase i) (readCut i w).after) := by
  cases n with
  | zero => simp [Table.check] at h
  | succ n =>
    rw [Table.check] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hr, hp⟩, hc⟩ := h
    have hm := perm_slots hp f
    refine ⟨hr, hm, fun i hi => ?_⟩
    obtain ⟨⟨he, hok⟩, hnext⟩ := hc i hi
    have hsub : (w.map (label f)) ⊆ (g.start.map f).flatMap triple := by
      intro a ha
      obtain ⟨e, hmem, htr⟩ := List.mem_flatMap.mp (hm.subset ha)
      exact List.mem_flatMap.mpr ⟨e, List.map_subset f hs hmem, htr⟩
    have hk := hf i (hs hi)
    have hview := inspect_cut (f := f) (q := readCut i w) (List.mem_map_of_mem (hs hi)) hd
      (by rw [← he]; exact hsub) (by rw [hk]; exact hok)
    rw [← he, hk] at hview
    obtain ⟨hshield, hgo, hstop⟩ := hview
    refine ⟨hshield, ?_⟩
    cases hb : (readCut i w).ready (g.kind i) with
    | false => exact ⟨.inl (hstop hb), by simp⟩
    | true =>
      simp only [hb, Bool.not_true, Bool.false_or] at hnext
      refine ⟨.inr ⟨_, _, (List.perm_cons_erase hi).map f, hgo hb, n, s.erase i,
        (readCut i w).after, ?_, hnext, rfl, rfl⟩, fun _ => ⟨hgo hb, hnext⟩⟩
      exact fun _ hx => hs (List.mem_of_mem_erase hx)

private def SoundTable (g : Table) : Prop := g.check (g.n + 1) g.start g.word = true

private theorem table_safe {g : Table} {f : Labels} (hf : TablesMatch g f)
    (hd : Separate (g.start.map f)) (h : SoundTable g) {P : Signals → Prop}
    (hr : ∀ s, s ⊆ g.start → g.rule s → ∀ X, Fits (g.start.map f) (s.map f) X → P X) :
    Safe (g.start.map f) (g.word.map (label f)) P := by
  refine ⟨tableInv g f, ⟨_, _, _, List.Subset.refl _, h, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨n, s, w, hs, hc, rfl, rfl⟩
  obtain ⟨hok, hp, hall⟩ := table_step hf hd hs hc
  refine ⟨List.map_subset f hs, hp, hr s hs hok, ?_⟩
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  exact ⟨(hall i hi).1, (hall i hi).2.1⟩

private def Timed (τ : Clock) (f : Labels) (l : List ℕ) : Prop :=
  l.Pairwise fun i j => (f i).2 = 1 → (f j).2 = 0 → τ (f i).1 < τ (f j).1

private def planInv (g : Table) (f : Labels) (τ : Clock) : Inv := fun p v =>
  ∃ n s w l, s ⊆ g.start ∧ g.check n s w ∧ g.plan s w l ∧ s.Perm l ∧ Timed τ f l ∧
    p = s.map f ∧ v = w.map (label f)

private theorem table_live {g : Table} {f : Labels} (hf : TablesMatch g f)
    (hd : Separate (g.start.map f)) (h : SoundTable g) {τ : Clock} (l : List ℕ)
    (hl : g.plan g.start g.word l = true ∧ g.start.Perm l) (ht : Timed τ f l) :
    Live (g.start.map f) (g.word.map (label f)) τ := by
  refine ⟨planInv g f τ, ⟨_, _, _, l, List.Subset.refl _, h, hl.1, hl.2, ht, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨n, s, w, order, hs, hc, hplan, hperm, htime, rfl, rfl⟩
  obtain ⟨_, hw, hall⟩ := table_step hf hd hs hc
  refine ⟨hw, fun b hb => ?_⟩
  cases order with
  | nil =>
    have : s = [] := by simpa using hperm
    cases b <;> simp [Due, this] at hb
  | cons i is =>
    simp only [Table.plan, Bool.and_eq_true, decide_eq_true_eq] at hplan
    obtain ⟨⟨hi, hready⟩, hnext⟩ := hplan
    obtain ⟨hm, hc'⟩ := (hall i hi).2.2 hready
    have hp := List.perm_cons_erase hi
    obtain ⟨ht', hrest⟩ := List.pairwise_cons.mp htime
    refine ⟨f i, ?_, _, _, hp.map f, hm, n - 1, s.erase i, _, is,
      fun _ hx => hs (List.mem_of_mem_erase hx), hc', hnext, (hp.symm.trans hperm).cons_inv,
      hrest, rfl, rfl⟩
    rintro hk k rfl
    obtain ⟨x, hx, htau⟩ := hb
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hx
    rcases List.mem_cons.mp (hperm.mem_iff.mp hj) with rfl | hj
    · rw [he] at hk; contradiction
    · have hlt := ht' j hj hk (by rw [he]; rfl)
      rw [he] at hlt
      exact hlt.trans_le htau

/-! ### The gates -/

private def copyTable : Table :=
  ⟨2, fun i => if i = 0 then 1 else 0, [0, 4, 5, 1, 3, 2], fun s => decide (1 ∈ s ∨ 0 ∉ s)⟩

private def andTable : Table :=
  ⟨3, fun i => if i = 2 then 0 else 1, [0, 3, 2, 4, 7, 8, 1, 6, 5],
    fun s => decide (2 ∈ s ∨ (0 ∉ s ∧ 1 ∉ s))⟩

private def orTable : Table :=
  ⟨5, fun i => if i < 2 then 1 else if i = 2 then 0 else i,
    [3, 11, 1, 13, 9, 4, 12, 8, 0, 5, 6, 7, 14, 10, 2], fun s => decide (2 ∈ s ∨ 0 ∉ s ∨ 1 ∉ s)⟩

private def forkTable : Table :=
  ⟨4, fun i => if i = 0 then 1 else if i < 3 then 0 else i,
    [9, 5, 0, 8, 3, 4, 11, 1, 10, 6, 7, 2], fun s => decide ((1 ∈ s ∧ 2 ∈ s) ∨ 0 ∉ s)⟩

private def choiceTable : Table :=
  ⟨7, forkTable.kind, [12, 8, 15, 11, 1, 13, 16, 0, 6, 7, 14, 20, 5, 2, 17, 3, 4, 18, 10, 19, 9],
    fun s => decide (1 ∈ s ∨ 2 ∈ s ∨ 0 ∉ s)⟩

private def sourceTable : Table := ⟨1, fun _ => 0, [0, 1, 2], fun _ => true⟩
private def sinkTable : Table := ⟨1, fun _ => 1, [0, 1, 2], fun _ => true⟩

private theorem copy_checked : SoundTable copyTable := by unfold SoundTable; decide +kernel
private theorem and_checked : SoundTable andTable := by unfold SoundTable; decide +kernel
private theorem or_checked : SoundTable orTable := by unfold SoundTable; decide +kernel
private theorem fork_checked : SoundTable forkTable := by unfold SoundTable; decide +kernel
private theorem choice_checked : SoundTable choiceTable := by unfold SoundTable; decide +kernel
private theorem source_checked : SoundTable sourceTable := by unfold SoundTable; decide +kernel
private theorem sink_checked : SoundTable sinkTable := by unfold SoundTable; decide +kernel

private structure Net where
  pool : Pool
  word : Word
  rule : Signals → Prop
  schedule : Clock → Prop

private def Net.join (a b : Net) : Net :=
  ⟨a.pool ++ b.pool, a.word ++ b.word, fun X => a.rule X ∧ b.rule X,
    fun τ => a.schedule τ ∧ b.schedule τ⟩

private def Net.empty : Net := ⟨[], [], fun _ => True, fun _ => True⟩

private structure Good (a : Net) : Prop where
  aux (x : Wire) (k : ℕ) : a.pool.count (x, k + 2) ≤ a.pool.count (recv x)
  safe : a.pool.Nodup → Safe a.pool a.word a.rule
  live : ∀ τ, a.schedule τ → Live a.pool a.word τ

private theorem Good.join {a b : Net} (ha : Good a) (hb : Good b) : Good (a.join b) where
  aux x k := by
    simp only [Net.join, List.count_append]
    exact Nat.add_le_add (ha.aux x k) (hb.aux x k)
  safe h := (ha.safe (List.nodup_append.mp h).1).append (hb.safe (List.nodup_append.mp h).2.1)
    (List.disjoint_of_nodup_append h)
  live τ h := (ha.live τ h.1).append (hb.live τ h.2)

private theorem good_empty : Good Net.empty where
  aux _ _ := le_rfl
  safe _ := by
    refine ⟨fun s v => s = [] ∧ v = [], ⟨rfl, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, rfl⟩; simp [Net.empty]
  live τ _ := by
    refine ⟨fun s v => s = [] ∧ v = [], ⟨rfl, rfl⟩, ?_⟩
    rintro _ _ ⟨rfl, rfl⟩; refine ⟨.refl _, ?_⟩; rintro (_ | k) <;> simp [Due]

private def block (g : Table) (f : Labels) (P : Signals → Prop) (T : Clock → Prop) : Net :=
  ⟨g.start.map f, g.word.map (label f), P, T⟩

private theorem block_good {g : Table} {f : Labels} {P : Signals → Prop} {T : Clock → Prop}
    (hg : SoundTable g) (hm : TablesMatch g f) (hd : Separate (g.start.map f))
    (ha : ∀ x k, (g.start.map f).count (x, k + 2) ≤ (g.start.map f).count (recv x))
    (hr : ∀ s, g.rule s → ∀ X : Signals,
      (∀ i ∈ g.start, (f i).2 = 0 → X (f i).1 → i ∉ s) →
      (∀ i ∈ g.start, (f i).2 = 1 → i ∉ s → X (f i).1) → P X)
    (ht : ∀ τ, T τ → ∃ l, (g.plan g.start g.word l = true ∧ g.start.Perm l) ∧ Timed τ f l) :
    Good (block g f P T) where
  aux := ha
  safe hn := by
    refine table_safe hm hd hg fun s hs h X hX => hr s h X ?_ ?_
    · intro i _ hk hx hi
      apply hX.1 _ _ hx
      rw [show send (f i).1 = f i by rw [send, ← hk]]
      exact List.mem_map_of_mem hi
    · intro i hi hk hne
      refine hX.2 _ (List.mem_map_of_mem hi) (by omega) ?_
      intro hmem
      obtain ⟨j, hj, he⟩ := List.mem_map.mp hmem
      have inj := (List.nodup_map_iff_inj_on (f := f) (show g.start.Nodup from
        List.nodup_range)).mp hn
      exact hne (inj j (hs hj) i hi he ▸ hj)
  live τ h := by
    obtain ⟨l, hl, ht⟩ := ht τ h
    exact table_live hm hd hg l hl ht

private def sink (x : Wire) : Net :=
  block sinkTable (fun _ => recv x) (fun _ => True) (fun _ => True)

private def source (x : Wire) : Net :=
  block sourceTable (fun _ => send x) (fun _ => True) (fun _ => True)

private def relay (x y : Wire) : Net :=
  block copyTable (fun i => if i = 0 then recv x else send y)
    (fun X => X y → X x) (fun τ => τ x < τ y)

private def fanLabels (x y z : Wire) (i : ℕ) : Event :=
  if i = 0 then recv x else if i = 1 then send y else if i = 2 then send z else (x, i)

private def mergeLabels (x y z : Wire) (i : ℕ) : Event :=
  if i = 0 then recv x else if i = 1 then recv y else if i = 2 then send z else (x, i)

private def fork (x y z : Wire) : Net :=
  block forkTable (fanLabels x y z) (fun X => X y ∨ X z → X x)
    (fun τ => τ x < τ y ∧ τ x < τ z)

private def choose (x y z : Wire) : Net :=
  block choiceTable (fanLabels x y z) (fun X => X y → X z → X x)
    (fun τ => τ x < τ y ∨ τ x < τ z)

private def both (x y z : Wire) : Net :=
  block andTable (mergeLabels x y z) (fun X => X z → X x ∧ X y)
    (fun τ => τ x < τ z ∧ τ y < τ z)

private def eitherGate (x y z : Wire) : Net :=
  block orTable (mergeLabels x y z) (fun X => X z → X x ∨ X y)
    (fun τ => τ x < τ z ∨ τ y < τ z)

private theorem sink_good (x : Wire) : Good (sink x) := by
  apply block_good sink_checked
  · intro i hi; rfl
  · intro a; simp [Table.start, sinkTable, List.range_succ, send, recv]
  · intro a k; simp [Table.start, sinkTable, List.range_succ, List.count_cons, recv]
  · intros; trivial
  · exact fun _ _ => ⟨[0], by decide +kernel, by simp [Timed]⟩

private theorem source_good (x : Wire) : Good (source x) := by
  apply block_good source_checked
  · intro i hi; rfl
  · intro a; simp [Table.start, sourceTable, List.range_succ, send, recv]
  · intro a k; simp [Table.start, sourceTable, List.range_succ, send, recv]
  · intros; trivial
  · exact fun _ _ => ⟨[0], by decide +kernel, by simp [Timed]⟩

private theorem relay_good {x y : Wire} (hne : x ≠ y) : Good (relay x y) := by
  apply block_good copy_checked
  · intro i _; simp [copyTable, send, recv, apply_ite Prod.snd]
  · intro a; simp [Table.start, copyTable, List.range_succ, send, recv]; grind
  · intro a k; simp [Table.start, copyTable, List.range_succ, List.count_cons, send, recv]
  · intro s h X ho hi hy
    change decide (1 ∈ s ∨ 0 ∉ s) = true at h
    exact hi 0 (by decide) rfl ((of_decide_eq_true h).resolve_left (ho 1 (by decide) rfl hy))
  · intro τ h
    exact ⟨[0, 1], by decide +kernel, by simpa [Timed, send, recv] using h⟩

private theorem fork_good {x y z : Wire} (hy : x ≠ y) (hz : x ≠ z) : Good (fork x y z) := by
  apply block_good fork_checked
  · intro i hi
    change i ∈ List.range 4 at hi
    simp only [List.range_succ, List.range_zero, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · intro a
    simp [Table.start, forkTable, List.range_succ, fanLabels, send, recv]
    grind
  · intro a k
    simp [Table.start, forkTable, List.range_succ, fanLabels, List.count_cons, send, recv]
    grind
  · intro s h X ho hi hsend
    change decide ((1 ∈ s ∧ 2 ∈ s) ∨ 0 ∉ s) = true at h
    apply hi 0 (by decide) rfl
    apply (of_decide_eq_true h).resolve_left
    rintro ⟨h₁, h₂⟩
    exact hsend.elim (fun a => ho 1 (by decide) rfl a h₁) (fun a => ho 2 (by decide) rfl a h₂)
  · intro τ h
    refine ⟨[0, 3, 1, 2], by decide +kernel, ?_⟩
    simpa [Timed, fanLabels, send, recv] using h

private theorem choose_good {x y z : Wire} (hy : x ≠ y) (hz : x ≠ z) :
    Good (choose x y z) := by
  apply block_good choice_checked
  · intro i hi
    change i ∈ List.range 7 at hi
    simp only [List.range_succ, List.range_zero, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro a
    simp [Table.start, choiceTable, List.range_succ, fanLabels, send, recv]
    grind
  · intro a k
    simp [Table.start, choiceTable, List.range_succ, fanLabels, List.count_cons, send, recv]
    grind
  · intro s h X ho hi h₁ h₂
    change decide (1 ∈ s ∨ 2 ∈ s ∨ 0 ∉ s) = true at h
    apply hi 0 (by decide) rfl
    exact ((of_decide_eq_true h).resolve_left (ho 1 (by decide) rfl h₁)).resolve_left
      (ho 2 (by decide) rfl h₂)
  · rintro τ (ht | ht)
    · refine ⟨[4, 2, 0, 6, 3, 1, 5], by decide +kernel, ?_⟩
      simpa [Timed, fanLabels, send, recv] using ht
    · refine ⟨[5, 6, 3, 1, 0, 4, 2], by decide +kernel, ?_⟩
      simpa [Timed, fanLabels, send, recv] using ht

private theorem both_good {x y z : Wire} (hx : x ≠ z) (hy : y ≠ z) : Good (both x y z) := by
  apply block_good and_checked
  · intro i hi
    change i ∈ List.range 3 at hi
    simp only [List.range_succ, List.range_zero, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · intro a
    simp [Table.start, andTable, List.range_succ, mergeLabels, send, recv]
    grind
  · intro a k
    simp [Table.start, andTable, List.range_succ, mergeLabels, List.count_cons, send, recv]
  · intro s h X ho hi h₂
    change decide (2 ∈ s ∨ (0 ∉ s ∧ 1 ∉ s)) = true at h
    obtain ⟨h₀, h₁⟩ := (of_decide_eq_true h).resolve_left (ho 2 (by decide) rfl h₂)
    exact ⟨hi 0 (by decide) rfl h₀, hi 1 (by decide) rfl h₁⟩
  · intro τ h
    refine ⟨[1, 0, 2], by decide +kernel, ?_⟩
    simpa [Timed, mergeLabels, send, recv] using h.symm

private theorem either_good {x y z : Wire} (hx : x ≠ z) (hy : y ≠ z) :
    Good (eitherGate x y z) := by
  apply block_good or_checked
  · intro i hi
    change i ∈ List.range 5 at hi
    simp only [List.range_succ, List.range_zero, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro a
    simp [Table.start, orTable, List.range_succ, mergeLabels, send, recv]
    grind
  · intro a k
    simp [Table.start, orTable, List.range_succ, mergeLabels, List.count_cons, send, recv]
    grind
  · intro s h X ho hi h₂
    change decide (2 ∈ s ∨ 0 ∉ s ∨ 1 ∉ s) = true at h
    exact ((of_decide_eq_true h).resolve_left (ho 2 (by decide) rfl h₂)).imp
      (hi 0 (by decide) rfl) (hi 1 (by decide) rfl)
  · rintro τ (ht | ht)
    · refine ⟨[3, 0, 4, 2, 1], by decide +kernel, ?_⟩
      simpa [Timed, mergeLabels, send, recv] using ht
    · refine ⟨[1, 4, 2, 0, 3], by decide +kernel, ?_⟩
      simpa [Timed, mergeLabels, send, recv] using ht

private def many (f : ℕ → Net) : ℕ → Net
  | 0 => Net.empty
  | n + 1 => (many f n).join (f n)

private theorem many_good {f : ℕ → Net} {n : ℕ} (h : ∀ i < n, Good (f i)) : Good (many f n) := by
  induction n with
  | zero => exact good_empty
  | succ n ih => exact (ih fun i hi => h i (by omega)).join (h n (by omega))

private theorem many_word (f : ℕ → Net) (n : ℕ) :
    (many f n).word = (List.range n).flatMap fun i => (f i).word := by
  induction n with
  | zero => rfl
  | succ n ih => simp [many, Net.join, ih, List.range_succ]

private theorem many_rule (f : ℕ → Net) (n : ℕ) (X : Signals) :
    (many f n).rule X ↔ ∀ i < n, (f i).rule X := by
  induction n with
  | zero => simp [many, Net.empty]
  | succ n ih => simp only [many, Net.join, ih, Nat.forall_lt_succ_right]

private theorem many_schedule (f : ℕ → Net) (n : ℕ) (τ : Clock) :
    (many f n).schedule τ ↔ ∀ i < n, (f i).schedule τ := by
  induction n with
  | zero => simp [many, Net.empty]
  | succ n ih => simp only [many, Net.join, ih, Nat.forall_lt_succ_right]

/-! ### Compiling a matrix of signed occurrences

Each variable owns two horizontal tracks, one per polarity. A column is a disjunction
of the tracks incident to it. The column results feed a conjunction whose output goes
back to the choices. A column starts with a copy of that feedback, so no column can
pass its test before feedback without a true incident track.
-/

private abbrev MatrixBits := ℕ → ℕ → Bool

private def feedback (i : ℕ) : Wire := (0, i, 0)
private def seed (j : ℕ) : Wire := (1, j, 0)
private def acc (j : ℕ) : Wire := (2, j, 0)
private def pin (i : ℕ) : Wire := (3, i, 0)
private def track (r j : ℕ) : Wire := (4, r, j)
private def tap (r j : ℕ) : Wire := (5, r, j)
private def column (r j : ℕ) : Wire := (6, r, j)

private def variableGates (i : ℕ) : Net :=
  (fork (feedback i) (feedback (i + 1)) (pin i)).join
    (choose (pin i) (track (2 * i) 0) (track (2 * i + 1) 0))

private def columnGates (m j : ℕ) : Net :=
  (fork (seed j) (seed (j + 1)) (column 0 j)).join
    (both (acc j) (column (2 * m) j) (acc (j + 1)))

private def cell (R : MatrixBits) (r j : ℕ) : Net :=
  (fork (track r j) (track r (j + 1)) (tap r j)).join
    (if R r j then eitherGate (column r j) (tap r j) (column (r + 1) j)
     else (sink (tap r j)).join (relay (column r j) (column (r + 1) j)))

private def rowGates (R : MatrixBits) (n r : ℕ) : Net :=
  (sink (track r n)).join (many (cell R r) n)

private def circuit (m n : ℕ) (R : MatrixBits) : Net :=
  (source (acc 0)).join <| (relay (acc n) (feedback 0)).join <|
  (relay (feedback m) (seed 0)).join <| (sink (seed n)).join <|
  (many variableGates m).join <| (many (columnGates m) n).join (many (rowGates R n) (2 * m))

private theorem circuit_good (m n : ℕ) (R : MatrixBits) : Good (circuit m n R) := by
  unfold circuit
  refine (source_good _).join ((relay_good (by simp [acc, feedback])).join
    ((relay_good (by simp [feedback, seed])).join ((sink_good _).join
      ((many_good ?_).join ((many_good ?_).join (many_good ?_))))))
  · intro i _
    exact (fork_good (by simp [feedback]) (by simp [feedback, pin])).join
      (choose_good (by simp [pin, track]) (by simp [pin, track]))
  · intro j _
    exact (fork_good (by simp [seed]) (by simp [seed, column])).join
      (both_good (by simp [acc]) (by simp [column, acc]))
  · intro r _
    refine (sink_good _).join (many_good fun j _ => ?_)
    unfold cell
    refine (fork_good (by simp [track]) (by simp [track, tap])).join ?_
    split
    · exact either_good (by simp [column]) (by simp [tap, column])
    · exact (sink_good _).join (relay_good (by simp [column]))

/-! ### Each wire has one producer and one consumer -/

private def hit (x y : Wire) : ℕ := if y = x then 1 else 0

private def wires (m n : ℕ) (x : Wire) : ℕ :=
  (∑ i ∈ Finset.range (m + 1), hit x (feedback i)) +
  (∑ j ∈ Finset.range (n + 1), hit x (seed j)) +
  (∑ j ∈ Finset.range (n + 1), hit x (acc j)) +
  (∑ i ∈ Finset.range m, hit x (pin i)) +
  (∑ r ∈ Finset.range (2 * m), ∑ j ∈ Finset.range (n + 1), hit x (track r j)) +
  (∑ r ∈ Finset.range (2 * m), ∑ j ∈ Finset.range n, hit x (tap r j)) +
  (∑ r ∈ Finset.range (2 * m + 1), ∑ j ∈ Finset.range n, hit x (column r j))

private theorem wires_le (m n : ℕ) (x : Wire) : wires m n x ≤ 1 := by
  obtain ⟨k, i, j⟩ := x
  simp only [wires, hit, feedback, seed, acc, pin, track, tap, column, Prod.mk.injEq, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_range]
  grind

private theorem count_many (f : ℕ → Net) (n : ℕ) (e : Event) :
    (many f n).pool.count e = ∑ i ∈ Finset.range n, (f i).pool.count e := by
  induction n with
  | zero => simp [many, Net.empty]
  | succ n ih => rw [many, Net.join, List.count_append, ih, Finset.sum_range_succ]

private theorem sum_pairs (f : ℕ → ℕ) (m : ℕ) :
    (∑ r ∈ Finset.range (2 * m), f r) =
      (∑ i ∈ Finset.range m, f (2 * i)) + (∑ i ∈ Finset.range m, f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun i => f (2 * i)), Finset.sum_range_succ (fun i => f (2 * i + 1))]
    ac_rfl

private theorem cell_send (R : MatrixBits) (r j : ℕ) (x : Wire) :
    (cell R r j).pool.count (send x) =
      hit x (track r (j + 1)) + hit x (tap r j) + hit x (column (r + 1) j) := by
  unfold cell
  split <;> simp [Net.join, fork, sink, eitherGate, relay, block, Table.start,
    forkTable, sinkTable, orTable, copyTable, List.range_succ, mergeLabels, fanLabels,
    List.count_cons, send, recv, hit, Nat.add_comm, Nat.add_assoc]

private theorem cell_recv (R : MatrixBits) (r j : ℕ) (x : Wire) :
    (cell R r j).pool.count (recv x) =
      hit x (track r j) + hit x (tap r j) + hit x (column r j) := by
  unfold cell
  split <;> simp [Net.join, fork, sink, eitherGate, relay, block, Table.start,
    forkTable, sinkTable, orTable, copyTable, List.range_succ, mergeLabels, fanLabels,
    List.count_cons, send, recv, hit, Nat.add_comm, Nat.add_assoc]

private theorem send_count (m n : ℕ) (R : MatrixBits) (x : Wire) :
    (circuit m n R).pool.count (send x) = wires m n x := by
  simp only [circuit, variableGates, columnGates, rowGates, Net.join, List.count_append,
    count_many, cell_send]
  rw [wires, Finset.sum_range_succ' (fun i => hit x (feedback i)),
    Finset.sum_range_succ' (fun j => hit x (seed j)),
    Finset.sum_range_succ' (fun j => hit x (acc j)),
    Finset.sum_range_succ' (fun r => ∑ j ∈ Finset.range n, hit x (column r j))]
  have ht : (∑ r ∈ Finset.range (2 * m), ∑ j ∈ Finset.range (n + 1), hit x (track r j)) =
      (∑ r ∈ Finset.range (2 * m), ∑ j ∈ Finset.range n, hit x (track r (j + 1))) +
      ∑ r ∈ Finset.range (2 * m), hit x (track r 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_range_succ' (fun j => hit x (track r j)) n
  rw [ht, sum_pairs (fun r => hit x (track r 0))]
  simp [source, relay, sink, both, choose, fork, block, Table.start, copyTable,
    sourceTable, sinkTable, andTable, choiceTable, forkTable, List.range_succ, fanLabels,
    mergeLabels, List.count_cons, send, recv, hit, Finset.sum_add_distrib]
  ac_rfl

private theorem recv_count (m n : ℕ) (R : MatrixBits) (x : Wire) :
    (circuit m n R).pool.count (recv x) = wires m n x := by
  simp only [circuit, variableGates, columnGates, rowGates, Net.join, List.count_append,
    count_many, cell_recv]
  rw [wires, Finset.sum_range_succ (fun i => hit x (feedback i)),
    Finset.sum_range_succ (fun j => hit x (seed j)),
    Finset.sum_range_succ (fun j => hit x (acc j)),
    Finset.sum_range_succ (fun r => ∑ j ∈ Finset.range n, hit x (column r j))]
  have ht : (∑ r ∈ Finset.range (2 * m), ∑ j ∈ Finset.range (n + 1), hit x (track r j)) =
      (∑ r ∈ Finset.range (2 * m), ∑ j ∈ Finset.range n, hit x (track r j)) +
      ∑ r ∈ Finset.range (2 * m), hit x (track r n) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_range_succ (fun j => hit x (track r j)) n
  rw [ht]
  simp [source, relay, sink, both, choose, fork, block, Table.start, copyTable,
    sourceTable, sinkTable, andTable, choiceTable, forkTable, List.range_succ, fanLabels,
    mergeLabels, List.count_cons, send, recv, hit, Finset.sum_add_distrib]
  ac_rfl

private theorem circuit_nodup (m n : ℕ) (R : MatrixBits) : (circuit m n R).pool.Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  rintro ⟨x, _ | _ | k⟩
  · exact (send_count m n R x).trans_le (wires_le m n x)
  · exact (recv_count m n R x).trans_le (wires_le m n x)
  · exact ((circuit_good m n R).aux x k).trans ((recv_count m n R x).trans_le (wires_le m n x))

private theorem circuit_paired (m n : ℕ) (R : MatrixBits) : Paired (circuit m n R).pool := by
  intro x hx
  rw [← List.count_pos_iff, recv_count, ← send_count, List.count_pos_iff]
  exact hx

private def selected (χ : ℕ → Prop) (r : ℕ) : Prop :=
  if r % 2 = 0 then χ (r / 2) else ¬ χ (r / 2)

private def Satisfiable (m n : ℕ) (R : MatrixBits) : Prop :=
  ∃ χ, ∀ j < n, ∃ r < 2 * m, selected χ r ∧ R r j

private theorem selected_even (χ : ℕ → Prop) (i : ℕ) : selected χ (2 * i) ↔ χ i := by
  simp [selected]

private theorem selected_odd (χ : ℕ → Prop) (i : ℕ) : selected χ (2 * i + 1) ↔ ¬ χ i := by
  simp [selected, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]

private theorem has_feedback (m n : ℕ) (R : MatrixBits) :
    send (feedback 0) ∈ (circuit m n R).pool := by
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _
    (List.mem_cons_self (a := send (feedback 0)) (l := []))))

private theorem cell_rule {X : Signals} {R : MatrixBits} {r j : ℕ} (h : (cell R r j).rule X) :
    (X (track r (j + 1)) ∨ X (tap r j) → X (track r j)) ∧
    (X (column (r + 1) j) → X (column r j) ∨ (R r j ∧ X (tap r j))) := by
  unfold cell at h
  refine ⟨h.1, ?_⟩
  have hh := h.2
  split at hh
  · rename_i he
    exact fun h => (hh h).imp_right fun hx => ⟨he, hx⟩
  · exact fun h => .inl (hh.2 h)

private theorem satisfying_of_clears (m n : ℕ) (R : MatrixBits)
    (hc : Clears spin ((circuit m n R).word.map (cross (circuit m n R).pool))) :
    Satisfiable m n R := by
  obtain ⟨X, hx, hno, hy⟩ := ((circuit_good m n R).safe (circuit_nodup m n R)).boundary
    (circuit_nodup m n R) (circuit_paired m n R) hc (has_feedback m n R)
  have hend : X (acc n) := by
    have h : acc n = feedback 0 ∨ X (acc n) := hy.2.1 (.inl rfl)
    exact h.resolve_left (by simp [acc, feedback])
  simp only [circuit, Net.join, many_rule, variableGates, columnGates, rowGates, source,
    sink, relay, fork, both, choose, block, true_and] at hx
  obtain ⟨_, hstart, hv, hc, hr⟩ := hx
  have hfb (i : ℕ) (hi : i ≤ m) : ¬ X (feedback i) := by
    induction i with
    | zero => exact hno
    | succ i ih => exact fun h => ih (by omega) ((hv i hi).1 (.inl h))
  have hseed (j : ℕ) (hj : j ≤ n) : ¬ X (seed j) := by
    induction j with
    | zero => exact fun h => hfb m le_rfl (hstart h)
    | succ j ih => exact fun h => ih (by omega) ((hc j hj).1 (.inl h))
  have hacc (j : ℕ) (hj : j ≤ n) : X (acc j) := by
    induction hj using Nat.decreasingInduction with
    | self => exact hend
    | of_succ j hj ih => exact ((hc j hj).2 ih).1
  let χ := fun i => X (track (2 * i) 0)
  have track_ok (r : ℕ) (h : r < 2 * m) (j : ℕ) (hj : j ≤ n) (ht : X (track r j)) :
      selected χ r := by
    have hzero : X (track r 0) := by
      induction j with
      | zero => exact ht
      | succ j ih => exact ih (by omega) ((cell_rule (hr r h j hj)).1 (.inl ht))
    rcases (show r = 2 * (r / 2) ∨ r = 2 * (r / 2) + 1 by omega) with he | he
    · rw [he, selected_even]; rw [he] at hzero; exact hzero
    · rw [he, selected_odd]; rw [he] at hzero
      exact fun hn => hfb _ (by omega) ((hv (r / 2) (by omega)).1
        (.inr ((hv (r / 2) (by omega)).2 hn hzero)))
  refine ⟨χ, fun j hj => ?_⟩
  have hc' (r : ℕ) (h : r ≤ 2 * m) (hcol : X (column r j)) :
      ∃ i < 2 * m, selected χ i ∧ R i j := by
    induction r with
    | zero => exact (hseed j hj.le ((hc j hj).1 (.inr hcol))).elim
    | succ r ih =>
      have hcell := cell_rule (hr r h j hj)
      rcases hcell.2 hcol with hx | ⟨hm, ht⟩
      · exact ih (by omega) hx
      · exact ⟨r, h, track_ok r h j hj.le (hcell.1 (.inr ht)), hm⟩
  exact hc' _ le_rfl ((hc j hj).2 (hacc (j + 1) hj)).2

/-- A column is already true at row `r` if an earlier selected track meets it. -/
private def lit (χ : ℕ → Prop) (R : MatrixBits) (r j : ℕ) : Prop :=
  ∃ i < r, selected χ i ∧ R i j

open Classical in
private noncomputable def times (K : ℕ) (χ : ℕ → Prop) (R : MatrixBits) : Clock := fun w =>
  let i := w.2.1
  let j := w.2.2
  match w.1 with
  | 0 => 3 * K + i
  | 1 => 4 * K + i
  | 2 => 2 * K + i
  | 3 => 3 * K + i + 1
  | 4 => (if selected χ i then 0 else 8 * K) + j
  | 5 => (if selected χ i then 0 else 8 * K) + j + 1
  | _ => (if lit χ R i j then K else 12 * K) + i

private theorem lit_succ (χ : ℕ → Prop) (R : MatrixBits) (r j : ℕ) :
    lit χ R (r + 1) j ↔ lit χ R r j ∨ (selected χ r ∧ R r j) := by
  constructor
  · rintro ⟨i, hi, h⟩
    rcases (show i < r ∨ i = r by omega) with h' | rfl
    · exact .inl ⟨i, h', h⟩
    · exact .inr h
  · rintro (⟨i, hi, h⟩ | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨r, by omega, h⟩

private theorem cell_schedule {K r j : ℕ} (hr : r < K) (hj : j + 1 < K)
    (χ : ℕ → Prop) (R : MatrixBits) : (cell R r j).schedule (times K χ R) := by
  classical
  unfold cell
  constructor
  · simp only [fork, block, times, track, tap]; omega
  · split
    · rename_i h
      simp only [eitherGate, block, times, column, tap, lit_succ, h]
      split_ifs <;> first | omega | tauto
    · rename_i h
      simp [sink, relay, block, times, column, Net.join, lit_succ, h]

private theorem clears_of_satisfying (m n : ℕ) (R : MatrixBits) (h : Satisfiable m n R) :
    Clears spin ((circuit m n R).word.map (cross (circuit m n R).pool)) := by
  classical
  obtain ⟨χ, hχ⟩ := h
  let K := 2 * m + n + 10
  have hK : K = 2 * m + n + 10 := rfl
  apply Live.clears ((circuit_good m n R).live (times K χ R) ?_)
    (circuit_nodup m n R) (circuit_paired m n R)
  simp only [circuit, Net.join, source, relay, block, sink, true_and, many_schedule]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [times, feedback, acc]; omega
  · simp only [times, feedback, seed]; omega
  · intro i hi
    simp only [variableGates, Net.join, fork, choose, block, times, feedback, pin, track,
      selected_even, selected_odd]
    split_ifs <;> omega
  · intro j hj
    have hy : lit χ R (2 * m) j := hχ j hj
    have hz : ¬ lit χ R 0 j := by simp [lit]
    simp only [columnGates, Net.join, fork, both, block, times, seed, column, acc, hy, hz,
      ↓reduceIte]
    omega
  · intro r hr
    simp only [rowGates, Net.join, sink, block, true_and, many_schedule]
    exact fun j hj => cell_schedule (by omega) (by omega) χ R

private def compileMatrix (m n : ℕ) (R : MatrixBits) :=
  let a := circuit m n R
  ranked spin (a.word.map (cross a.pool))

private theorem matrix_iff (m n : ℕ) (R : MatrixBits) :
    (WellFormed (compileMatrix m n R) ∧ SortingByTranspositionsFeasible (compileMatrix m n R)) ↔
      Satisfiable m n R := by
  have hn := circuit_nodup m n R
  obtain ⟨_, h, hs⟩ := (circuit_good m n R).safe hn
  have hp := cross_perm (circuit_paired m n R) hn (hs _ _ h).2.1
  have hne := hp.mem_iff.mpr ((mem_triples (e := send (feedback 0)) (i := 0)).mpr
    ⟨has_feedback m n R, by simp⟩)
  exact (ranked_iff (hp.nodup_iff.mpr (nodup_triples hn)) (List.ne_nil_of_mem hne)
    (spin_closed hp)).trans ⟨satisfying_of_clears m n R, clears_of_satisfying m n R⟩

/-! ### Polynomial-time construction of the circuit -/

private abbrev MatrixData := List ℕ × List (List ℕ)

private def incidence (p : MatrixData) (r j : ℕ) : Bool := decide (r ∈ p.2.getD j [])

private def output (p : MatrixData) := compileMatrix p.1.length p.2.length (incidence p)

private theorem wireEq : RawEq Wire :=
  rawEqProd PolyRaw.natEq (rawEqProd PolyRaw.natEq PolyRaw.natEq)

private theorem eventEq : RawEq Event := rawEqProd wireEq PolyRaw.natEq

section

variable {β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawMem [DecidableEq β] (he : RawEq β) {x : α → β} {l : α → List β}
    (hx : PolyRaw x) (hl : PolyRaw l) : PolyRaw fun a => decide (x a ∈ l a) := by
  refine ((PolyRaw.pair ((PolyRaw.pair hl hx).comp (rawIdxOf he)) (hl.comp PolyRaw.length)).comp
    PolyRaw.natLt).congr fun a => ?_
  simp [List.idxOf_lt_length_iff]

private theorem rawConstMap {g : α → ℕ → β} (l : List ℕ) (h : ∀ i, PolyRaw fun a => g a i) :
    PolyRaw fun a => l.map (g a) := by
  induction l with
  | nil => exact PolyRaw.nil
  | cons i l ih => exact PolyRaw.cons (h i) ih

private def RawNet (u : α → Net) :=
  (PolyRaw fun a => (u a).pool) ∧ (PolyRaw fun a => (u a).word)

private theorem RawNet.join {u v : α → Net} (hu : RawNet u) (hv : RawNet v) :
    RawNet fun a => (u a).join (v a) :=
  ⟨PolyRaw.append hu.1 hv.1, PolyRaw.append hu.2 hv.2⟩

private theorem rawMany {f : α → ℕ → Net} {n : α → ℕ}
    (hn : PolyRaw fun a => List.range (n a)) (hf : RawNet fun p : α × ℕ => f p.1 p.2) :
    RawNet fun a => many (f a) (n a) := by
  constructor
  · refine (PolyRaw.listFlatMap (f := fun a i => (f a i).pool) hn hf.1).congr fun a => ?_
    change _ = (many (f a) (n a)).pool
    induction n a with
    | zero => rfl
    | succ k ih => simp [many, Net.join, ih, List.range_succ]
  · exact (PolyRaw.listFlatMap (f := fun a i => (f a i).word) hn hf.2).congr
      fun a => (many_word _ _).symm

private theorem rawBlock (g : Table) (f : α → Labels)
    (P : α → Signals → Prop) (T : α → Clock → Prop)
    (h : ∀ i, PolyRaw fun a => f a i) : RawNet fun a => block g (f a) (P a) (T a) := by
  refine ⟨rawConstMap g.start h, rawConstMap (g := fun a => label (f a)) g.word fun i => ?_⟩
  exact PolyRaw.pair (h (i / 3)) (PolyRaw.const (i % 3))

private theorem rawSink {x : α → Wire} (h : PolyRaw x) : RawNet fun a => sink (x a) := by
  unfold sink
  apply rawBlock; intro i; exact PolyRaw.pair h (PolyRaw.const 1)

private theorem rawSource {x : α → Wire} (h : PolyRaw x) : RawNet fun a => source (x a) := by
  unfold source
  apply rawBlock; intro i; exact PolyRaw.pair h (PolyRaw.const 0)

private theorem rawRelay {x y : α → Wire} (hx : PolyRaw x) (hy : PolyRaw y) :
    RawNet fun a => relay (x a) (y a) := by
  unfold relay
  apply rawBlock; intro i
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]; exact PolyRaw.pair hx (PolyRaw.const 1)
  · simp only [hi, ↓reduceIte]; exact PolyRaw.pair hy (PolyRaw.const 0)

private theorem rawFan {x y z : α → Wire} (hx : PolyRaw x) (hy : PolyRaw y) (hz : PolyRaw z)
    (i : ℕ) : PolyRaw fun a => fanLabels (x a) (y a) (z a) i := by
  unfold fanLabels
  split_ifs
  · exact PolyRaw.pair hx (PolyRaw.const 1)
  · exact PolyRaw.pair hy (PolyRaw.const 0)
  · exact PolyRaw.pair hz (PolyRaw.const 0)
  · exact PolyRaw.pair hx (PolyRaw.const i)

private theorem rawMerge {x y z : α → Wire} (hx : PolyRaw x) (hy : PolyRaw y) (hz : PolyRaw z)
    (i : ℕ) : PolyRaw fun a => mergeLabels (x a) (y a) (z a) i := by
  unfold mergeLabels
  split_ifs
  · exact PolyRaw.pair hx (PolyRaw.const 1)
  · exact PolyRaw.pair hy (PolyRaw.const 1)
  · exact PolyRaw.pair hz (PolyRaw.const 0)
  · exact PolyRaw.pair hx (PolyRaw.const i)

private theorem rawFork {x y z : α → Wire} (hx : PolyRaw x) (hy : PolyRaw y) (hz : PolyRaw z) :
    RawNet fun a => fork (x a) (y a) (z a) := by
  unfold fork; apply rawBlock; exact rawFan hx hy hz

private theorem rawChoice {x y z : α → Wire} (hx : PolyRaw x) (hy : PolyRaw y) (hz : PolyRaw z) :
    RawNet fun a => choose (x a) (y a) (z a) := by
  unfold choose; apply rawBlock; exact rawFan hx hy hz

private theorem rawBoth {x y z : α → Wire} (hx : PolyRaw x) (hy : PolyRaw y) (hz : PolyRaw z) :
    RawNet fun a => both (x a) (y a) (z a) := by
  unfold both; apply rawBlock; exact rawMerge hx hy hz

private theorem rawEither {x y z : α → Wire} (hx : PolyRaw x) (hy : PolyRaw y) (hz : PolyRaw z) :
    RawNet fun a => eitherGate (x a) (y a) (z a) := by
  unfold eitherGate; apply rawBlock; exact rawMerge hx hy hz

private theorem rawWire (k : ℕ) {i j : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw fun a => (k, i a, j a) := PolyRaw.pair (PolyRaw.const k) (PolyRaw.pair hi hj)

private theorem rawVariable {i : α → ℕ} (hi : PolyRaw i) : RawNet fun a => variableGates (i a) := by
  have hp := rawWire 3 hi (PolyRaw.const 0)
  have hr := PolyRaw.natMul (PolyRaw.const 2) hi
  exact (rawFork (rawWire 0 hi (PolyRaw.const 0)) (rawWire 0 (hi.comp PolyRaw.succ)
    (PolyRaw.const 0)) hp).join (rawChoice hp (rawWire 4 hr (PolyRaw.const 0))
      (rawWire 4 (hr.comp PolyRaw.succ) (PolyRaw.const 0)))

private theorem rawColumn {m j : α → ℕ} (hm : PolyRaw m) (hj : PolyRaw j) :
    RawNet fun a => columnGates (m a) (j a) := by
  have hs := hj.comp PolyRaw.succ
  exact (rawFork (rawWire 1 hj (PolyRaw.const 0)) (rawWire 1 hs (PolyRaw.const 0))
    (rawWire 6 (PolyRaw.const 0) hj)).join (rawBoth (rawWire 2 hj (PolyRaw.const 0))
      (rawWire 6 (PolyRaw.natMul (PolyRaw.const 2) hm) hj) (rawWire 2 hs (PolyRaw.const 0)))

private theorem rawCell {p : α → MatrixData} {r j : α → ℕ} (hp : PolyRaw p) (hr : PolyRaw r)
    (hj : PolyRaw j) : RawNet fun a => cell (incidence (p a)) (r a) (j a) := by
  have hi := rawMem PolyRaw.natEq hr ((PolyRaw.pair (hp.comp PolyRaw.snd)
    (PolyRaw.pair hj (PolyRaw.const ([] : List ℕ)))).comp rawGetD)
  have ht := rawWire 5 hr hj
  have hc := rawWire 6 hr hj
  have hc' := rawWire 6 (hr.comp PolyRaw.succ) hj
  have h₁ := rawEither hc ht hc'
  have h₂ := (rawSink ht).join (rawRelay hc hc')
  unfold cell
  refine (rawFork (rawWire 4 hr hj) (rawWire 4 hr (hj.comp PolyRaw.succ)) ht).join ?_
  exact ⟨(PolyRaw.ite hi h₁.1 h₂.1).congr
    (fun a => by simp [incidence, column, tap, apply_ite Net.pool]),
    (PolyRaw.ite hi h₁.2 h₂.2).congr
      (fun a => by simp [incidence, column, tap, apply_ite Net.word])⟩

end

private theorem rawRows :
    RawNet fun p : MatrixData × ℕ => rowGates (incidence p.1) p.1.2.length p.2 := by
  have hn : PolyRaw fun p : MatrixData × ℕ => p.1.2 := PolyRaw.fst.comp PolyRaw.snd
  exact (rawSink (rawWire 4 PolyRaw.snd (hn.comp PolyRaw.length))).join
    (rawMany (f := fun p j => cell (incidence p.1) p.2 j) (hn.comp PolyRaw.rangeLength)
      (rawCell (PolyRaw.fst.comp PolyRaw.fst) (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd))

private theorem rawCircuit :
    RawNet fun p : MatrixData => circuit p.1.length p.2.length (incidence p) := by
  have hv : PolyRaw fun p : MatrixData => p.1 := PolyRaw.fst
  have hm := hv.comp PolyRaw.length
  have hc : PolyRaw fun p : MatrixData => p.2 := PolyRaw.snd
  have hn := hc.comp PolyRaw.length
  have ht : PolyRaw fun p : MatrixData => List.range (2 * p.1.length) :=
    ((PolyRaw.append hv hv).comp PolyRaw.rangeLength).congr fun p => by simp [two_mul]
  have h₁ := rawMany (f := fun _ i => variableGates i) (hv.comp PolyRaw.rangeLength)
    (rawVariable PolyRaw.snd)
  have h₂ := rawMany (f := fun p j => columnGates p.1.length j) (hc.comp PolyRaw.rangeLength)
    (rawColumn (PolyRaw.fst.comp hm) PolyRaw.snd)
  have h₃ := rawMany (f := fun p r => rowGates (incidence p) p.2.length r) ht rawRows
  exact (rawSource (PolyRaw.const (acc 0))).join <|
    (rawRelay (rawWire 2 hn (PolyRaw.const 0)) (PolyRaw.const (feedback 0))).join <|
    (rawRelay (rawWire 0 hm (PolyRaw.const 0)) (PolyRaw.const (seed 0))).join <|
    (rawSink (rawWire 1 hn (PolyRaw.const 0))).join (h₁.join (h₂.join h₃))

private theorem rawCross : PolyRaw fun p : Pool × Letter => cross p.1 p.2 := by
  have ha : PolyRaw fun p : Pool × Letter => p.2 := PolyRaw.snd
  have he := ha.comp PolyRaw.fst
  have hw := he.comp PolyRaw.fst
  have hk := he.comp PolyRaw.snd
  have hi := ha.comp PolyRaw.snd
  have send' := PolyRaw.pair hw (PolyRaw.const 0)
  have recv' := PolyRaw.pair hw (PolyRaw.const 1)
  have hm := rawMem eventEq send' PolyRaw.fst
  have hk₀ := (PolyRaw.pair hk (PolyRaw.const 0)).comp PolyRaw.natEq
  have hk₁ := (PolyRaw.pair hk (PolyRaw.const 1)).comp PolyRaw.natEq
  have hi₁ := (PolyRaw.pair hi (PolyRaw.const 1)).comp PolyRaw.natEq
  have hi₂ := (PolyRaw.pair hi (PolyRaw.const 2)).comp PolyRaw.natEq
  refine (PolyRaw.ite hm (PolyRaw.ite hk₀
    (PolyRaw.ite hi₁ (PolyRaw.pair recv' (PolyRaw.const 1))
      (PolyRaw.ite hi₂ (PolyRaw.pair he (PolyRaw.const 1)) ha))
    (PolyRaw.ite (PolyRaw.boolOp (· && ·) hk₁ hi₁) (PolyRaw.pair send' (PolyRaw.const 2)) ha))
    ha).congr fun p => ?_
  simp only [cross, send, recv, decide_eq_true_eq, Bool.and_eq_true]
  congr 1

private theorem rawSpin : PolyRaw spin := by
  have hi : PolyRaw fun p : Letter => p.2 := PolyRaw.snd
  exact (PolyRaw.pair PolyRaw.fst (PolyRaw.ite ((PolyRaw.pair hi (PolyRaw.const 2)).comp
    PolyRaw.natEq) (PolyRaw.const 0) (hi.comp PolyRaw.succ))).congr fun p => by
      simp only [spin, decide_eq_true_eq]

private theorem rawRender [BitstringEncoding α] {g : α → Net} (hg : RawNet g) :
    PolyRaw fun a => (g a).word.map (cross (g a).pool) :=
  PolyRaw.listMap (h := fun a => (g a).word) (f := fun a => cross (g a).pool) hg.2
    ((PolyRaw.pair (PolyRaw.fst.comp hg.1) PolyRaw.snd).comp rawCross)

private theorem rawOutput : PolyRaw output :=
  (rawRender rawCircuit).comp (rawRanked (rawEqProd eventEq PolyRaw.natEq) rawSpin)

/-! ### Exact hitting set

Number elements by their first occurrence in the flattened family, not by enumerating an
upper bound supplied in binary. Repeated positions leave unused choices. For each row
one positive clause requires a hit; one negative clause per distinct pair forbids two hits.
-/

open ExactHittingSet (ExactHittingSetInstance ExactHittingSetFeasible exactHittingSetDec)

private def clauses (vs s : List ℕ) : List (List ℕ) :=
  (s.map fun x => 2 * vs.idxOf x) :: s.flatMap fun x => s.flatMap fun y =>
    if x = y then [] else [[2 * vs.idxOf x + 1, 2 * vs.idxOf y + 1]]

private def toMatrix (a : ExactHittingSetInstance) : MatrixData :=
  (a.2.flatten, a.2.flatMap (clauses a.2.flatten))

private def meets (m : ℕ) (χ : ℕ → Prop) (c : List ℕ) : Prop :=
  ∃ r ∈ c, r < 2 * m ∧ selected χ r

private theorem output_iff (p : MatrixData) :
    (WellFormed (output p) ∧ SortingByTranspositionsFeasible (output p)) ↔
    ∃ χ, ∀ c ∈ p.2, meets p.1.length χ c := by
  refine (matrix_iff p.1.length p.2.length (incidence p)).trans ?_
  apply exists_congr
  intro χ
  constructor
  · intro h c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨r, hr, hs, hm⟩ := h j hj
    refine ⟨r, ?_, hr, hs⟩
    simpa only [incidence, List.getD_eq_getElem _ _ hj, decide_eq_true_eq] using hm
  · intro h j hj
    obtain ⟨r, hm, hr, hs⟩ := h _ (List.getElem_mem hj)
    exact ⟨r, hr, hs, by simp only [incidence, List.getD_eq_getElem _ _ hj, decide_eq_true_eq, hm]⟩

private theorem row_iff {vs s : List ℕ} (hs : s ⊆ vs) (hn : s.Nodup) {χ : ℕ → Prop}
    {W : Finset ℕ} (hw : ∀ x ∈ s, χ (vs.idxOf x) ↔ x ∈ W) :
    (∀ c ∈ clauses vs s, meets vs.length χ c) ↔ (s.filter (· ∈ W)).length = 1 := by
  let neg := fun x y : ℕ => [2 * vs.idxOf x + 1, 2 * vs.idxOf y + 1]
  have hlt (x : ℕ) (hx : x ∈ s) : 2 * vs.idxOf x + 1 < 2 * vs.length := by
    have := List.idxOf_lt_length_of_mem (hs hx); omega
  have hpair (x y : ℕ) (hx : x ∈ s) (hy : y ∈ s) :
      meets vs.length χ (neg x y) ↔ x ∉ W ∨ y ∉ W := by
    simp [meets, neg, selected_odd, hlt x hx, hlt y hy, hw x hx, hw y hy]
  constructor
  · intro h
    obtain ⟨r, hr, _, hsel⟩ := h _ (List.mem_cons_self (a := s.map fun x => 2 * vs.idxOf x))
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have hxW := (hw x hx).mp ((selected_even _ _).mp hsel)
    have hu (y : ℕ) (hy : y ∈ s) (hyW : y ∈ W) : y = x := by
      by_contra hne
      have hm : neg x y ∈ clauses vs s := List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, by simp [neg, Ne.symm hne]⟩⟩)
      exact ((hpair x y hx hy).mp (h _ hm)).elim (· hxW) (· hyW)
    rw [← List.toFinset_card_of_nodup (hn.filter _), Finset.card_eq_one]
    refine ⟨x, ?_⟩
    ext y
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
    exact ⟨fun h => hu y h.1 h.2, by rintro rfl; exact ⟨hx, hxW⟩⟩
  · intro h
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp h
    have hz' : z ∈ s ∧ z ∈ W := by
      have hm : z ∈ s.filter (· ∈ W) := by simp [hz]
      simpa using hm
    have hu (x : ℕ) (hx : x ∈ s) (hw : x ∈ W) : x = z := by
      have hm : x ∈ s.filter (· ∈ W) := by simp [hx, hw]
      rw [hz] at hm
      exact List.eq_of_mem_singleton hm
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact ⟨_, List.mem_map_of_mem hz'.1, by have := hlt z hz'.1; omega,
        (selected_even _ _).mpr ((hw z hz'.1).mpr hz'.2)⟩
    · obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp hmem
      obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp h
      split at h
      · contradiction
      · rename_i hne
        rw [List.eq_of_mem_singleton h]
        apply (hpair x y hx hy).mpr
        exact or_iff_not_imp_left.mpr fun h h' => hne ((hu _ hx (not_not.mp h)).trans
          (hu _ hy h').symm)

private theorem exact_iff (a : ExactHittingSetInstance) (ha : ExactHittingSet.WellFormed a) :
    (WellFormed (output (toMatrix a)) ∧ SortingByTranspositionsFeasible (output (toMatrix a))) ↔
      ExactHittingSetFeasible a := by
  classical
  rw [output_iff]
  have hsub (s : List ℕ) (hs : s ∈ a.2) : s ⊆ a.2.flatten :=
    fun _ hx => List.mem_flatten.mpr ⟨s, hs, hx⟩
  constructor
  · rintro ⟨χ, hχ⟩
    let W := (Finset.range a.1).filter fun x => χ (a.2.flatten.idxOf x)
    refine ⟨W, fun x hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1, fun s hs => ?_⟩
    have he (x : ℕ) (hx : x ∈ s) : χ (a.2.flatten.idxOf x) ↔ x ∈ W := by
      simp [W, (ha s hs).2 x hx]
    exact (row_iff (hsub s hs) (ha s hs).1 he).mp fun c hc =>
      hχ c (List.mem_flatMap.mpr ⟨s, hs, hc⟩)
  · rintro ⟨W, _, hW⟩
    let χ := fun i => a.2.flatten.getD i 0 ∈ W
    refine ⟨χ, fun c hc => ?_⟩
    obtain ⟨s, hs, hc⟩ := List.mem_flatMap.mp hc
    have he (x : ℕ) (hx : x ∈ s) : χ (a.2.flatten.idxOf x) ↔ x ∈ W := by
      have hi := List.idxOf_lt_length_of_mem (hsub s hs hx)
      simp only [χ, List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi]
    exact (row_iff (hsub s hs) (ha s hs).1 he).mpr (hW s hs) c hc

private def validInput (a : ExactHittingSetInstance) : Bool :=
  a.2.all fun s => s.all fun x => decide (x < a.1) && decide (s.count x = 1)

private theorem validInput_iff (a : ExactHittingSetInstance) :
    validInput a ↔ ExactHittingSet.WellFormed a := by
  simp only [validInput, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h s hs
    refine ⟨List.nodup_iff_count_le_one.mpr fun x => ?_, fun x hx => (h s hs x hx).1⟩
    by_cases hx : x ∈ s
    · exact (h s hs x hx).2.le
    · rw [List.count_eq_zero.mpr hx]; exact Nat.zero_le _
  · exact fun h s hs x hx => ⟨(h s hs).2 x hx, List.count_eq_one_of_mem (h s hs).1 hx⟩

private def noInstance : SortingByTranspositionsInstance := ([0, 2, 1, 3], 0)

private theorem reject : ¬ SortingByTranspositionsFeasible noInstance := by
  rintro ⟨ops, hk, _, h⟩
  have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
  rw [hnil] at h
  exact (by decide : ¬ ([0, 2, 1, 3] : List ℕ) = List.range 4) h

private def reduceInstance (a : ExactHittingSetInstance) : SortingByTranspositionsInstance :=
  if validInput a then output (toMatrix a) else noInstance

private theorem reduce_correct (a : ExactHittingSetInstance) :
    (ExactHittingSet.WellFormed a ∧ ExactHittingSetFeasible a) ↔
    (WellFormed (reduceInstance a) ∧ SortingByTranspositionsFeasible (reduceInstance a)) := by
  unfold reduceInstance
  split
  · rename_i h
    have hw := (validInput_iff a).mp h
    exact (and_iff_right hw).trans (exact_iff a hw).symm
  · rename_i h
    exact iff_of_false (fun hx => h ((validInput_iff a).mpr hx.1)) (fun hx => reject hx.2)

private theorem rawAll {β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).all (p a) := by
  have h := rawFilter (p := fun a b => !(p a b)) hl (PolyRaw.boolOp (fun x _ => !x) hp hp)
  refine ((PolyRaw.pair (h.comp PolyRaw.length) (PolyRaw.const 0)).comp PolyRaw.natEq).congr
    fun a => ?_
  rw [Bool.eq_iff_iff]
  simp [List.filter_eq_nil_iff]

private theorem rawCount : PolyRaw fun p : List ℕ × ℕ => p.1.count p.2 := by
  have h := rawFilter (l := fun p : List ℕ × ℕ => p.1) (p := fun p i => decide (i = p.2))
    PolyRaw.fst ((PolyRaw.pair PolyRaw.snd (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.natEq)
  refine (h.comp PolyRaw.length).congr fun p => ?_
  have he : (fun x : ℕ => decide (x = p.2)) = (fun x => x == p.2) := by
    funext x; rw [Bool.eq_iff_iff]; simp
  simp only [List.count_eq_countP, List.countP_eq_length_filter, he]

private theorem rawValid : PolyRaw validInput := by
  unfold validInput
  apply rawAll PolyRaw.snd
  apply rawAll PolyRaw.snd
  exact PolyRaw.boolOp (· && ·)
    ((PolyRaw.pair PolyRaw.snd (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))).comp
      PolyRaw.natLt)
    ((PolyRaw.pair ((PolyRaw.pair (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd).comp rawCount)
      (PolyRaw.const 1)).comp PolyRaw.natEq)

private theorem rawClauses [BitstringEncoding α] {vs s : α → List ℕ}
    (hv : PolyRaw vs) (hs : PolyRaw s) : PolyRaw fun a => clauses (vs a) (s a) := by
  have hi : PolyRaw fun p : α × ℕ => 2 * (vs p.1).idxOf p.2 :=
    PolyRaw.natMul (PolyRaw.const 2) ((PolyRaw.pair (PolyRaw.fst.comp hv) PolyRaw.snd).comp
      (rawIdxOf PolyRaw.natEq))
  have hx := PolyRaw.fst (α := α × ℕ) (β := ℕ) |>.comp (hi.comp PolyRaw.succ)
  have hy : PolyRaw fun p : (α × ℕ) × ℕ => 2 * (vs p.1.1).idxOf p.2 + 1 :=
    (PolyRaw.pair (PolyRaw.fst.comp PolyRaw.fst) PolyRaw.snd).comp (hi.comp PolyRaw.succ)
  have heq : PolyRaw fun p : (α × ℕ) × ℕ => decide (p.1.2 = p.2) :=
    (PolyRaw.pair (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd).comp PolyRaw.natEq
  unfold clauses
  apply PolyRaw.cons
  · exact PolyRaw.listMap (f := fun a x => 2 * (vs a).idxOf x) hs hi
  · apply PolyRaw.listFlatMap hs
    apply PolyRaw.listFlatMap (PolyRaw.fst.comp hs)
    refine (PolyRaw.ite heq PolyRaw.nil (PolyRaw.singleton (PolyRaw.cons hx
      (PolyRaw.singleton hy)))).congr fun p => ?_
    simp only [decide_eq_true_eq]

private theorem rawMatrix : PolyRaw toMatrix := by
  have hs : PolyRaw fun a : ExactHittingSetInstance => a.2 := PolyRaw.snd
  have hv : PolyRaw fun a : ExactHittingSetInstance => a.2.flatten := hs.comp PolyRaw.flatten
  have hc : PolyRaw fun p : ExactHittingSetInstance × List ℕ => p.1.2.flatten :=
    (PolyRaw.fst.comp hs).comp PolyRaw.flatten
  exact PolyRaw.pair hv (PolyRaw.listFlatMap (f := fun a => clauses a.2.flatten) hs
    (rawClauses hc PolyRaw.snd))

private theorem rawReduce : PolyRaw reduceInstance :=
  PolyRaw.ite rawValid (rawMatrix.comp rawOutput) (PolyRaw.const noInstance)

/-- **SAT reduces to SORTING BY TRANSPOSITIONS.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Bulteau, Fertin and Rusu (2012). -/
public theorem satDec_polyManyOneRed_sortingByTranspositions :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec sortingByTranspositionsDec := by
  refine ExactHittingSet.satDec_polyManyOneRed_exactHittingSet.trans
    ⟨fun x => bitEncode
      ((bitDecode (α := ExactHittingSetInstance) x).elim noInstance reduceInstance),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          polyCanonical_nat)))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat))) rawReduce noInstance).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := ExactHittingSetInstance) x with
  | none => simp [exactHittingSetDec, sortingByTranspositionsDec, hx, reject]
  | some a =>
    simp only [exactHittingSetDec, sortingByTranspositionsDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (reduce_correct a)

end MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions
