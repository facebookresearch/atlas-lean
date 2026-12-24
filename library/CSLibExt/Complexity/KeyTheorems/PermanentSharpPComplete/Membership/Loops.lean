/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership.Decode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The loops of the permanent verifier

Loop A counts the dimension `n` down in binary, building the row marker `0^{n-1} 1` and the
used-column vector `0^n` (`absA_run`). Loop B reads the matrix and the certificate one entry at a
time; after a full row of `n` entries it has checked that the certificate row is one-hot at an
unused column where the matrix has a `1` (`absB_row`, `absB_rows`). The verifier accepts exactly
the certificates that are the permutation matrix of a permutation `σ` with all entries
`(i, σ i)` equal to `1`, padded with `false` (`coreN_spec`, `Target`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership

/-! ### Loop A -/

theorem absA_of_nil (st : St) (h : st.c = []) : absA st = st := by
  simp [absA, h]

-- Loop A counts down. From a verifier state with canonical counter of value $v$, after $k \le
-- v$ units of loop A the counter is canonical of value $v - k$, the bits "$t + 1 = v$" for $t < k$
-- (in order) have been appended to `Y` and $k$ bits `false` to `X`, and the other components are
-- unchanged.
theorem absA_run (st : St) (hc : Canon st.c) (k : ℕ) (hk : k ≤ val st.c) :
    ∃ c', Canon c' ∧ val c' = val st.c - k ∧
      absA^[k] st = ⟨c', st.E, st.M,
        st.Y ++ (List.range k).map (fun t => decide (t + 1 = val st.c)),
        st.X ++ List.replicate k false, st.ok, st.seen⟩ := by
  induction k with
  | zero => exact ⟨st.c, hc, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨c', hc', hv, he⟩ := ih (by omega)
    have hne : c' ≠ [] := by
      intro h
      rw [h] at hv
      simp [val] at hv
      omega
    obtain ⟨h1, h2⟩ := dec_spec hc' hne
    refine ⟨dec c', h1, by omega, ?_⟩
    have hz : decide (dec c' = []) = decide (k + 1 = val st.c) := by
      have := val_eq_zero h1
      by_cases h : k + 1 = val st.c
      · simp only [h, decide_true, decide_eq_true_eq]
        exact (val_eq_zero h1).mp (by omega)
      · simp only [h, decide_false, decide_eq_false_iff_not]
        intro h'
        rw [h'] at h2
        simp [val] at h2
        omega
    rw [Function.iterate_succ_apply', he, absA]
    simp only [hne, ite_false, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.replicate_succ', hz]

theorem absA_iterate_fix (st : St) (h : st.c = []) (k : ℕ) : absA^[k] st = st := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, absA_of_nil st h]

/-! ### Loop B -/

theorem absB_c (st : St) : (absB st).c = st.c := by
  unfold absB
  split <;> rfl

theorem absB_iterate_c (st : St) (k : ℕ) : (absB^[k] st).c = st.c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', absB_c, ih]

theorem absB_of_nil (st : St) (h : st.E = []) : absB st = st := by
  unfold absB
  rw [h]

theorem absB_iterate_fix (st : St) (h : st.E = []) (k : ℕ) : absB^[k] st = st := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, absB_of_nil st h]

-- Flags after a run of entries. Starting from flags $(\mathit{ok}, \mathit{seen})$, apply
-- `flagsB m ((m && !e) || (m && x)) c` for successive entry bits $e$, certificate bits $m$,
-- used-column bits $x$ and marker bits $c$, as long as all four lists are nonempty.
def runF : Bool → Bool → List Bool → List Bool → List Bool → List Bool → Bool × Bool
  | ok, seen, e :: es, m :: ms, x :: xs, c :: cs =>
    runF (flagsB m ((m && !e) || (m && x)) c ok seen).1
      (flagsB m ((m && !e) || (m && x)) c ok seen).2 es ms xs cs
  | ok, seen, _, _, _, _ => (ok, seen)

-- A run of entries. For lists `es`, `ms`, `xs`, `cs` of the same length $j$, loop B run $j$
-- times on a state whose `E`, `M`, `Y`, `X` start with `es`, `ms`, `cs`, `xs` removes them from the
-- fronts, appends `cs` to `Y` and `zipWith (· || ·) xs ms` to `X`, keeps the counter, and sets the
-- flags to `runF ok seen es ms xs cs`.
theorem absB_run (c E M T X : List Bool) (ok seen : Bool) (es ms xs cs : List Bool)
    (h1 : ms.length = es.length) (h2 : xs.length = es.length) (h3 : cs.length = es.length) :
    absB^[es.length] ⟨c, es ++ E, ms ++ M, cs ++ T, xs ++ X, ok, seen⟩ =
      ⟨c, E, M, T ++ cs, X ++ List.zipWith (· || ·) xs ms,
        (runF ok seen es ms xs cs).1, (runF ok seen es ms xs cs).2⟩ := by
  induction es generalizing ms xs cs T X ok seen with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff] at h1 h2 h3
    subst h1 h2 h3
    simp [runF]
  | cons e es ih =>
    match ms, xs, cs, h1, h2, h3 with
    | m :: ms, x :: xs, c0 :: cs, h1, h2, h3 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3
      rw [List.length_cons, Function.iterate_succ_apply]
      have hs : absB ⟨c, e :: es ++ E, m :: ms ++ M, c0 :: cs ++ T, x :: xs ++ X, ok, seen⟩ =
          ⟨c, es ++ E, ms ++ M, cs ++ (T ++ [c0]), xs ++ (X ++ [x || m]),
            (flagsB m ((m && !e) || (m && x)) c0 ok seen).1,
            (flagsB m ((m && !e) || (m && x)) c0 ok seen).2⟩ := by
        simp [absB]
      rw [hs, ih _ _ _ _ _ _ _ h1 h2 h3]
      simp [runF]

-- One-hot row. The bit string of length $L$ whose $k$-th bit is true exactly when $k = j$; all
-- bits are `false` when $j \ge L$.
def onehot : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, 0 => true :: List.replicate L false
  | L + 1, j + 1 => false :: onehot L j

@[simp] theorem length_onehot (L j : ℕ) : (onehot L j).length = L := by
  induction L generalizing j with
  | zero => rfl
  | succ L ih => cases j <;> simp [onehot, ih]

theorem onehot_getElem? (L j k : ℕ) :
    (onehot L j)[k]? = if k < L then some (decide (k = j)) else none := by
  induction L generalizing j k with
  | zero => simp [onehot]
  | succ L ih =>
    cases j <;> cases k <;> simp [onehot, ih, List.getElem?_replicate]

-- A good row. A certificate row `mr` is good for a matrix row `er` and a used-column vector
-- `xr` when `mr` is the one-hot row of length $L$ at some $j < L$ with `er` true and `xr` false at
-- position $j$.
def RowP (L : ℕ) (er mr xr : List Bool) : Prop :=
  ∃ j < L, mr = onehot L j ∧ er[j]? = some true ∧ xr[j]? = some false

theorem eq_replicate_false {l : List Bool} : true ∉ l ↔ l = List.replicate l.length false := by
  constructor
  · intro h
    exact List.eq_replicate_iff.mpr ⟨rfl, fun b hb => by cases b <;> simp_all⟩
  · intro h
    rw [h]
    simp [List.mem_replicate]

theorem RowP_cons (L : ℕ) (e m x : Bool) (er mr xr : List Bool) (h2 : mr.length = L) :
    RowP (L + 1) (e :: er) (m :: mr) (x :: xr) ↔
      (m = false ∧ RowP L er mr xr) ∨ (m = true ∧ e = true ∧ x = false ∧ true ∉ mr) := by
  constructor
  · rintro ⟨j, hj, hm, he, hx⟩
    cases j with
    | zero =>
      simp only [onehot, List.cons.injEq] at hm
      refine .inr ⟨hm.1, by simpa using he, by simpa using hx, ?_⟩
      rw [hm.2]
      simp [List.mem_replicate]
    | succ j =>
      simp only [onehot, List.cons.injEq] at hm
      exact .inl ⟨hm.1, j, by omega, hm.2, by simpa using he, by simpa using hx⟩
  · rintro (⟨rfl, j, hj, hm, he, hx⟩ | ⟨rfl, rfl, rfl, hmr⟩)
    · exact ⟨j + 1, by omega, by simp [onehot, hm], by simpa using he, by simpa using hx⟩
    · refine ⟨0, by omega, ?_, rfl, rfl⟩
      rw [eq_replicate_false.mp hmr, h2]
      rfl

-- For rows of length $L + 1$ and the marker `false`$^L$ `true`, the run of entries resets the row
-- flag; it keeps `ok` exactly when `ok` was true and either the row flag was set and the
-- certificate row has no `true`, or it was not set and the row is good.
theorem runF_row (L : ℕ) (er mr xr : List Bool) (h1 : er.length = L + 1)
    (h2 : mr.length = L + 1) (h3 : xr.length = L + 1) (ok seen : Bool) :
    (runF ok seen er mr xr (List.replicate L false ++ [true])).2 = false ∧
    ((runF ok seen er mr xr (List.replicate L false ++ [true])).1 = true ↔
      ok = true ∧ if seen then true ∉ mr else RowP (L + 1) er mr xr) := by
  induction L generalizing er mr xr ok seen with
  | zero =>
    match er, mr, xr, h1, h2, h3 with
    | [e], [m], [x], _, _, _ =>
      cases seen <;> cases m <;> cases e <;> cases x <;> cases ok <;>
        simp [runF, flagsB, RowP, onehot]
  | succ L ih =>
    match er, mr, xr, h1, h2, h3 with
    | e :: er, m :: mr, x :: xr, h1, h2, h3 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3
      simp only [List.replicate_succ, List.cons_append, runF]
      refine ⟨(ih er mr xr h1 h2 h3 _ _).1, ?_⟩
      rw [(ih er mr xr h1 h2 h3 _ _).2, RowP_cons _ _ _ _ _ _ _ h2]
      cases seen <;> cases m <;> cases e <;> cases x <;> cases ok <;> simp [flagsB]

-- Row marker. The bit string of $L$ bits `false` followed by one bit `true`.
abbrev zrow (L : ℕ) : List Bool := List.replicate L false ++ [true]

-- One row of loop B. Let `er`, `mr`, `xr` be bit strings of length $L + 1$. Loop B run $L + 1$
-- times on a state with `er` and `mr` at the fronts of `E` and `M`, marker `zrow L`, used-column
-- vector `xr` and flag `seen` false removes `er` and `mr`, keeps the counter, the marker and `seen`
-- false, replaces the used-column vector by `zipWith (· || ·) xr mr`, and makes `ok` true exactly
-- when `ok` was true and `mr` is a good row for `er` and `xr` (`RowP`).
theorem absB_row (L : ℕ) (c E M : List Bool) (ok : Bool) (er mr xr : List Bool)
    (h1 : er.length = L + 1) (h2 : mr.length = L + 1) (h3 : xr.length = L + 1) :
    ∃ ok', absB^[L + 1] ⟨c, er ++ E, mr ++ M, zrow L, xr, ok, false⟩ =
      ⟨c, E, M, zrow L, List.zipWith (· || ·) xr mr, ok', false⟩ ∧
      (ok' = true ↔ ok = true ∧ RowP (L + 1) er mr xr) := by
  have h := absB_run c E M [] [] ok false er mr xr (zrow L) (by omega) (by omega) (by simp; omega)
  rw [h1] at h
  simp only [List.append_nil, List.nil_append] at h
  obtain ⟨hs, hok⟩ := runF_row L er mr xr h1 h2 h3 ok false
  rw [hs] at h
  refine ⟨_, h, ?_⟩
  simpa using hok

-- Used column. Column $k$ is used by the first $R$ rows of width $n$ of a certificate $M$ when
-- $M$ has a `true` at position $i n + k$ for some $i < R$.
def ColUsed (n R : ℕ) (M : List Bool) (k : ℕ) : Prop := ∃ i < R, M[i * n + k]? = some true

-- Good rows. The first $R$ rows of width $n$ of a certificate $M$ are good for entry bits $E$
-- and a used-column vector $X$ when there are pairwise distinct columns $c_0, \dots, c_{R-1}$, each
-- less than $n$, with $X$ false at each $c_i$ and $E$ true at position $i n + c_i$, such that the
-- first $R n$ bits of $M$ are the one-hot rows of width $n$ at $c_0, \dots, c_{R-1}$.
def RowsP (n R : ℕ) (E M X : List Bool) : Prop :=
  ∃ cols : List ℕ, cols.length = R ∧ M.take (R * n) = (cols.map (onehot n)).flatten ∧
    (∀ i (h : i < cols.length), cols[i] < n ∧ E[i * n + cols[i]]? = some true) ∧ cols.Nodup ∧
    ∀ j ∈ cols, X[j]? = some false

-- In the concatenation of the one-hot rows of width $n$ at a list of columns, column $k < n$ has a
-- `true` in some row exactly when $k$ is in the list.
theorem colUsed_flatten (n : ℕ) (cols : List ℕ) (k : ℕ) (hk : k < n) :
    (∃ i < cols.length, ((cols.map (onehot n)).flatten)[i * n + k]? = some true) ↔ k ∈ cols := by
  induction cols with
  | nil => simp
  | cons c cols ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_cons, List.mem_cons]
    constructor
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero =>
        rw [List.getElem?_append_left (by simp; omega), onehot_getElem?] at h
        rw [Nat.zero_mul, Nat.zero_add, ite_eq_left hk, Option.some.injEq,
          decide_eq_true_eq] at h
        exact .inl h
      | succ i =>
        rw [List.getElem?_append_right (by simp; nlinarith)] at h
        simp only [length_onehot] at h
        have : (i + 1) * n + k - n = i * n + k := by rw [Nat.succ_mul]; omega
        rw [this] at h
        exact .inr (ih.mp ⟨i, by omega, h⟩)
    · rintro (rfl | h)
      · refine ⟨0, by omega, ?_⟩
        rw [List.getElem?_append_left (by simp; omega), onehot_getElem?]
        simp [hk]
      · obtain ⟨i, hi, h⟩ := ih.mpr h
        refine ⟨i + 1, by omega, ?_⟩
        rw [List.getElem?_append_right (by simp; nlinarith)]
        simp only [length_onehot]
        have : (i + 1) * n + k - n = i * n + k := by rw [Nat.succ_mul]; omega
        rw [this, h]

-- The one-hot rows of width $n$ at a list of columns have total length the list's length times $n$.
theorem length_flatten_onehot (n : ℕ) (cols : List ℕ) :
    ((cols.map (onehot n)).flatten).length = cols.length * n := by
  induction cols with
  | nil => simp
  | cons c cols ih => simp [ih, Nat.succ_mul]; ring

-- If the first $R n$ bits of a certificate are the one-hot rows of width $n$ at $R$ columns, then
-- column $k < n$ is used by the first $R$ rows exactly when it is one of those columns.
theorem colUsed_of_take {n R : ℕ} {M : List Bool} {cols : List ℕ}
    (hM : M.take (R * n) = (cols.map (onehot n)).flatten) (hc : cols.length = R) {k : ℕ}
    (hk : k < n) : ColUsed n R M k ↔ k ∈ cols := by
  rw [← colUsed_flatten n cols k hk, ← hM, hc, ColUsed]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [List.getElem?_take, ite_eq_left (by nlinarith)]

instance (n R : ℕ) (M : List Bool) (k : ℕ) : Decidable (ColUsed n R M k) := by
  unfold ColUsed; infer_instance

-- Let $E$, $M$, $X$, $X_1$ be bit strings with $(R + 1) n \le |E| \le |M|$ and $|X| = n$, and for
-- every $k < n$ let bit $k$ of $X_1$ be bit $k$ of $X$ or "column $k$ is used by the first $R$ rows
-- of $M$". Then the first $R + 1$ rows of width $n$ of $M$ are good for $E$ and $X$ exactly when
-- the first $R$ rows are, and row $R$ of $M$ (bits $R n$ to $R n + n - 1$) is a good row for row
-- $R$ of $E$ and $X_1$.
theorem rowsP_succ (n R : ℕ) (E M X X1 : List Bool) (hE : (R + 1) * n ≤ E.length)
    (hM : E.length ≤ M.length) (hX : X.length = n)
    (hc1 : ∀ k < n, X1[k]? = some (X[k]?.getD false || decide (ColUsed n R M k))) :
    RowsP n (R + 1) E M X ↔
      RowsP n R E M X ∧ RowP n ((E.drop (R * n)).take n) ((M.drop (R * n)).take n) X1 := by
  have hRn : (R + 1) * n = R * n + n := by ring
  have htake : M.take ((R + 1) * n) = M.take (R * n) ++ (M.drop (R * n)).take n := by
    rw [hRn, List.take_add]
  constructor
  · rintro ⟨cols', hlen, hMt, hEc, hnd, hXc⟩
    rcases List.eq_nil_or_concat cols' with rfl | ⟨cols, j, rfl⟩
    · simp at hlen
    simp only [List.concat_eq_append] at hlen hMt hEc hnd hXc
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
    rw [htake, List.map_append, List.flatten_append] at hMt
    obtain ⟨hMt1, hMt2⟩ := List.append_inj hMt (by
      rw [length_flatten_onehot, List.length_take, hlen]; omega)
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hMt2
    rw [List.nodup_append] at hnd
    have hj := hEc cols.length (by simp)
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_singleton] at hj
    refine ⟨⟨cols, hlen, hMt1, fun i hi => ?_, hnd.1, fun j' hj' => hXc j' (by simp [hj'])⟩,
      j, hj.1, hMt2, ?_, ?_⟩
    · have := hEc i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · rw [List.getElem?_take, ite_eq_left hj.1, List.getElem?_drop, ← hlen]
      exact hj.2
    · rw [hc1 j hj.1, hXc j (by simp)]
      simp only [colUsed_of_take hMt1 hlen hj.1]
      have : j ∉ cols := fun h => hnd.2.2 j h j (by simp) rfl
      simp [this]
  · rintro ⟨⟨cols, hlen, hMt, hEc, hnd, hXc⟩, j, hj, hmr, her, hxr⟩
    rw [hc1 j hj] at hxr
    simp only [colUsed_of_take hMt hlen hj] at hxr
    have hX : X[j]?.getD false = false ∧ j ∉ cols := by
      revert hxr; cases X[j]?.getD false <;> simp
    refine ⟨cols ++ [j], by simp [hlen], ?_, fun i hi => ?_, ?_, fun j' hj' => ?_⟩
    · rw [htake, hMt, hmr]; simp
    · simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [List.getElem_append_left hi]; exact hEc i hi
      · simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_singleton]
        refine ⟨hj, ?_⟩
        rw [List.getElem?_take, ite_eq_left hj, List.getElem?_drop, ← hlen] at her
        exact her
    · rw [List.nodup_append]
      refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb
      rintro rfl
      exact hX.2 (hb ▸ ha)
    · simp only [List.mem_append, List.mem_singleton] at hj'
      rcases hj' with hj' | rfl
      · exact hXc j' hj'
      · rw [List.getElem?_eq_getElem (by omega)] at hX ⊢
        simpa using hX.1


-- Rows of loop B. If `E` has at least $R (L + 1)$ bits and `M` at least as many as `E`, then
-- loop B run $R (L + 1)$ times from counter `c`, entry bits `E`, certificate `M`, marker `zrow L`,
-- used-column vector $X$ of length $L + 1$ and flags `ok`, false drops the first $R (L + 1)$ bits
-- of `E` and `M`, keeps the counter, the marker and the row flag false, gives a used-column vector
-- of length $L + 1$ whose bit $k$ is true exactly when bit $k$ of $X$ is true or column $k$ is used
-- by the first $R$ rows of `M`, and makes `ok` true exactly when `ok` was true and the first $R$
-- rows of `M` are good for `E` and $X$ (`RowsP`).
theorem absB_rows (L : ℕ) (c : List Bool) (R : ℕ) : ∀ (E M X : List Bool) (ok : Bool),
    R * (L + 1) ≤ E.length → E.length ≤ M.length → X.length = L + 1 →
    ∃ X' ok', absB^[R * (L + 1)] ⟨c, E, M, zrow L, X, ok, false⟩ =
        ⟨c, E.drop (R * (L + 1)), M.drop (R * (L + 1)), zrow L, X', ok', false⟩ ∧
      X'.length = L + 1 ∧
      (∀ k < L + 1, X'[k]? = some (X[k]?.getD false || decide (ColUsed (L + 1) R M k))) ∧
      (ok' = true ↔ ok = true ∧ RowsP (L + 1) R E M X) := by
  induction R with
  | zero =>
    intro E M X ok _ _ hX
    refine ⟨X, ok, by simp, hX, fun k hk => ?_, ?_⟩
    · simp [ColUsed, List.getElem?_eq_getElem (show k < X.length by omega)]
    · exact ⟨fun h => ⟨h, [], rfl, by simp, by simp, List.nodup_nil, by simp⟩, fun h => h.1⟩
  | succ R ih =>
    intro E M X ok hE hM hX
    set n := L + 1 with hn
    obtain ⟨X1, ok1, h1, hX1, hc1, hok1⟩ := ih E M X ok (by nlinarith) hM hX
    have hsplitE : E.drop (R * n) = (E.drop (R * n)).take n ++ E.drop ((R + 1) * n) := by
      rw [show (R + 1) * n = R * n + n by ring, ← List.drop_drop, List.take_append_drop]
    have hsplitM : M.drop (R * n) = (M.drop (R * n)).take n ++ M.drop ((R + 1) * n) := by
      rw [show (R + 1) * n = R * n + n by ring, ← List.drop_drop, List.take_append_drop]
    have hRn : (R + 1) * n = R * n + n := by ring
    have hlE : ((E.drop (R * n)).take n).length = L + 1 := by
      simp only [List.length_take, List.length_drop]; omega
    have hlM : ((M.drop (R * n)).take n).length = L + 1 := by
      simp only [List.length_take, List.length_drop]; omega
    obtain ⟨ok2, h2, hok2⟩ := absB_row L c (E.drop ((R + 1) * n)) (M.drop ((R + 1) * n)) ok1
      _ _ X1 hlE hlM hX1
    refine ⟨List.zipWith (· || ·) X1 ((M.drop (R * n)).take n), ok2, ?_,
      by rw [List.length_zipWith, hX1, hlM]; omega, ?_, ?_⟩
    · have hit : ∀ st : St, absB^[(R + 1) * n] st = absB^[n] (absB^[R * n] st) := fun st => by
        rw [show (R + 1) * n = n + R * n by ring, Function.iterate_add_apply]
      rw [hit, h1]
      conv_lhs => rw [hsplitE, hsplitM]
      exact h2
    · intro k hk
      have hlt : R * n + k < M.length := by omega
      rw [List.getElem?_zipWith, hc1 k hk, List.getElem?_take, ite_eq_left hk, List.getElem?_drop,
        List.getElem?_eq_getElem hlt]
      have hcu : ColUsed n (R + 1) M k ↔ ColUsed n R M k ∨ M[R * n + k]? = some true := by
        unfold ColUsed
        constructor
        · rintro ⟨i, hi, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact .inl ⟨i, hi, h⟩
          · exact .inr h
        · rintro (⟨i, hi, h⟩ | h)
          · exact ⟨i, by omega, h⟩
          · exact ⟨R, by omega, h⟩
      rw [List.getElem?_eq_getElem hlt] at hcu
      simp only [hcu, Option.some.injEq]
      cases M[R * n + k] <;> simp
    · rw [hok2, hok1, rowsP_succ n R E M X X1 hE hM hX hc1, and_assoc]

-- One entry of loop B keeps a false `ok` false.
theorem absB_ok_false (st : St) (h : st.ok = false) : (absB st).ok = false := by
  unfold absB
  split
  · exact h
  · simp [flagsB, h]

-- Loop B keeps a false `ok` false.
theorem absB_iterate_ok_false (st : St) (h : st.ok = false) (k : ℕ) :
    (absB^[k] st).ok = false := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact absB_ok_false _ ih

-- Acceptance after loop B. For entry bits $E$ and a certificate $w$ with $|E| \le |w|$, and $N
-- \ge |E|$, loop B run $N$ times from the state with empty counter, entry bits $E$, certificate
-- $w$, marker `zrow L`, used-column vector of $L + 1$ bits `false`, `ok` true and `seen` false
-- reaches an accepted state exactly when there is $R$ with $|E| = R (L + 1)$, the first $R$ rows of
-- width $L + 1$ of $w$ good for $E$ and the all-`false` vector, no `true` in $w$ after its first $R
-- (L + 1)$ bits, and every column $k < L + 1$ used by the first $R$ rows of $w$.
theorem loopB_accept (L : ℕ) (E w : List Bool) (hEw : E.length ≤ w.length) (N : ℕ)
    (hN : E.length ≤ N) :
    accept (absB^[N] ⟨[], E, w, zrow L, List.replicate (L + 1) false, true, false⟩) = true ↔
      ∃ R, E.length = R * (L + 1) ∧ RowsP (L + 1) R E w (List.replicate (L + 1) false) ∧
        true ∉ w.drop (R * (L + 1)) ∧ ∀ k < L + 1, ColUsed (L + 1) R w k := by
  obtain ⟨R, r, hdiv, hr⟩ : ∃ R r, E.length = R * (L + 1) + r ∧ r < L + 1 :=
    ⟨E.length / (L + 1), E.length % (L + 1),
      by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by omega)⟩
  obtain ⟨X', ok', h1, hX', hc', hok'⟩ := absB_rows L [] R E w (List.replicate (L + 1) false)
    true (by omega) hEw (by simp)
  have hsplit : absB^[N] ⟨[], E, w, zrow L, List.replicate (L + 1) false, true, false⟩ =
      absB^[N - R * (L + 1)]
        ⟨[], E.drop (R * (L + 1)), w.drop (R * (L + 1)), zrow L, X', ok', false⟩ := by
    rw [← h1, ← Function.iterate_add_apply]
    congr 1
    omega
  rw [hsplit]
  by_cases hr0 : r = 0
  · have hE' : E.drop (R * (L + 1)) = [] := List.drop_eq_nil_of_le (by omega)
    rw [absB_iterate_fix _ hE', accept]
    simp only [hE', true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, -, hX, hok⟩
      refine ⟨R, by omega, by simpa using hok'.mp hok, hw, fun k hk => ?_⟩
      have := hc' k hk
      rw [List.getElem?_eq_getElem (by omega)] at this
      simp only [Option.some.injEq] at this
      have hk' : X'[k]'(by omega) = true := by
        cases hx : X'[k]'(by omega)
        · exact absurd (hx ▸ List.getElem_mem (by omega)) hX
        · rfl
      simpa [List.getElem?_replicate, hk, hk'] using this
    · rintro ⟨R', hR', hP, hw, hcov⟩
      have hRR : R' = R := Nat.eq_of_mul_eq_mul_right (show 0 < L + 1 by omega) (by omega)
      subst hRR
      refine ⟨hw, by simp [zrow], fun hf => ?_, hok'.mpr ⟨rfl, hP⟩⟩
      obtain ⟨k, hk, hkf⟩ := List.getElem_of_mem hf
      have := hc' k (by omega)
      rw [List.getElem?_eq_getElem hk] at this
      simp [hkf, show k < L + 1 by omega, hcov k (by omega)] at this
  · have hlenE : (E.drop (R * (L + 1))).length = r := by simp; omega
    have hrun := absB_run [] [] ((w.drop (R * (L + 1))).drop r)
      (List.replicate (L - r) false ++ [true]) (X'.drop r) ok' false (E.drop (R * (L + 1)))
      ((w.drop (R * (L + 1))).take r) (X'.take r) (List.replicate r false)
      (by simp; omega) (by simp; omega) (by simp; omega)
    rw [hlenE] at hrun
    have hz : zrow L = List.replicate r false ++ (List.replicate (L - r) false ++ [true]) := by
      rw [zrow, ← List.append_assoc, ← List.replicate_add]
      congr 2; omega
    simp only [List.append_nil, List.take_append_drop] at hrun
    rw [← hz] at hrun
    rw [show N - R * (L + 1) = (N - R * (L + 1) - r) + r by omega, Function.iterate_add_apply,
      hrun, absB_iterate_fix _ rfl]
    constructor
    · intro h
      simp only [accept, decide_eq_true_eq] at h
      obtain ⟨-, -, -, hY, -⟩ := h
      apply absurd hY
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [List.replicate_succ', ← List.append_assoc, List.getLast?_append]; simp
    · rintro ⟨R', hR', -⟩
      exfalso
      have h1 : (R' * (L + 1)) % (L + 1) = (R * (L + 1) + r) % (L + 1) := by rw [← hR', hdiv]
      rw [Nat.mul_mod_left, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at h1
      omega

-- Columns of a permutation. For a permutation $\sigma$ of $\{0, \dots, n - 1\}$, the list
-- $\sigma(0), \dots, \sigma(n - 1)$.
def colsOf {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (σ i).val

/-- **Permutation matrix of a permutation.** For a permutation $\sigma$ of $\{0, \dots, n - 1\}$,
the concatenation, for $i = 0, \dots, n - 1$ in order, of the bit string of length $n$ that is
true exactly at position $\sigma(i)$ (positions counted from $0$): the $n \times n$ permutation
matrix of $\sigma$ in row-major order. -/
def cert {n : ℕ} (σ : Equiv.Perm (Fin n)) : List Bool := ((colsOf σ).map (onehot n)).flatten

theorem length_cert {n : ℕ} (σ : Equiv.Perm (Fin n)) : (cert σ).length = n * n := by
  rw [cert, length_flatten_onehot]; simp [colsOf]

/-- **Accepted certificates.** For a dimension $n$, entry bits $E = E_0 E_1 \dots$ and a
certificate $w$ (bit strings, positions counted from $0$): $E$ has $n^2$ bits, and there is a
permutation $\sigma$ of $\{0, \dots, n - 1\}$ with $E_{i n + \sigma(i)}$ true for every $i < n$
such that $w$ is the row-major permutation matrix of $\sigma$ followed by $|w| - n^2$ bits
false. -/
def Target (n : ℕ) (E w : List Bool) : Prop :=
  E.length = n * n ∧ ∃ σ : Equiv.Perm (Fin n),
    (∀ i : Fin n, E[i.val * n + (σ i).val]? = some true) ∧
    w = cert σ ++ List.replicate (w.length - n * n) false

theorem onehot_inj {n c c' : ℕ} (hc : c < n) (h : onehot n c = onehot n c') : c = c' := by
  have := congrArg (·[c]?) h
  simp only [onehot_getElem?, ite_eq_left hc] at this
  simpa using this

theorem certL_inj {n : ℕ} {cols cols' : List ℕ} (hl : cols.length = cols'.length)
    (hc : ∀ c ∈ cols, c < n)
    (h : (cols.map (onehot n)).flatten = (cols'.map (onehot n)).flatten) : cols = cols' := by
  induction cols generalizing cols' with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons c cols ih =>
    match cols', hl with
    | c' :: cols', hl =>
      simp only [List.map_cons, List.flatten_cons] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
      rw [onehot_inj (hc c (by simp)) h1,
        ih (by simpa using hl) (fun c hc' => hc c (by simp [hc'])) h2]

-- Distinct permutations have distinct permutation matrices.
theorem cert_inj {n : ℕ} : Function.Injective (cert (n := n)) := by
  intro σ τ h
  have := certL_inj (by simp [colsOf]) (fun c hc => by
    simp only [colsOf, List.mem_ofFn] at hc
    obtain ⟨i, rfl⟩ := hc
    exact (σ i).isLt) h
  ext i
  have := congrArg (·[i.val]?) this
  simpa [colsOf] using this

-- If $|E| \le |w|$, then there is $R$ with $|E| = R n$, the first $R$ rows of width $n$ of $w$ good
-- for $E$ and the all-`false` used-column vector of length $n$, no `true` in $w$ after its first $R
-- n$ bits and every column $k < n$ used by the first $R$ rows of $w$, exactly when `Target n E w`
-- holds.
theorem rows_target (n : ℕ) (E w : List Bool) (hEw : E.length ≤ w.length) :
    (∃ R, E.length = R * n ∧ RowsP n R E w (List.replicate n false) ∧
        true ∉ w.drop (R * n) ∧ ∀ k < n, ColUsed n R w k) ↔
      Target n E w := by
  constructor
  · rintro ⟨R, hR, ⟨cols, hlen, hMt, hEc, hnd, -⟩, hw, hcov⟩
    have hlt : ∀ c ∈ cols, c < n := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact (hEc i hi).1
    have hmem : ∀ k < n, k ∈ cols := fun k hk => (colUsed_of_take hMt hlen hk).mp (hcov k hk)
    have hfs : cols.toFinset = Finset.range n := by
      ext k
      simp only [List.mem_toFinset, Finset.mem_range]
      exact ⟨hlt k, hmem k⟩
    have hcn : cols.length = n := by
      rw [← List.toFinset_card_of_nodup hnd, hfs, Finset.card_range]
    have hRn : R = n := by omega
    rw [hRn] at hR hMt hw hcov
    let f : Fin n → Fin n := fun i => ⟨cols[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩
    have hf : Function.Injective f := by
      intro i j hij
      simp only [f, Fin.mk.injEq] at hij
      exact Fin.ext ((hnd.getElem_inj_iff).mp hij)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
    have hcols : colsOf σ = cols := by
      apply List.ext_getElem (by simp [colsOf, hcn])
      intro i h1 h2
      simp only [colsOf, List.getElem_ofFn]
      rfl
    refine ⟨by omega, σ, fun i => ?_, ?_⟩
    · exact (hEc i.val (by omega)).2
    · have hw' : w.drop (n * n) = List.replicate (w.length - n * n) false := by
        rw [eq_replicate_false.mp hw]; simp
      rw [← List.take_append_drop (n * n) w, hw', cert, hcols, ← hMt]
      simp only [List.length_append, List.length_take, List.length_replicate]
      congr 2
      omega
  · rintro ⟨hE, σ, hσ, hw⟩
    have hlw : n * n ≤ w.length := by omega
    have hcols : (colsOf σ).length = n := by simp [colsOf]
    have htake : w.take (n * n) = cert σ := by
      rw [hw, List.take_left' (length_cert σ)]
    have hdrop : w.drop (n * n) = List.replicate (w.length - n * n) false := by
      rw [hw, List.drop_left' (length_cert σ)]
      simp [length_cert]
    refine ⟨n, hE, ⟨colsOf σ, hcols, htake, fun i hi => ?_, ?_, fun j hj => ?_⟩, ?_, fun k hk => ?_⟩
    · simp only [colsOf, List.getElem_ofFn]
      exact ⟨(σ _).isLt, hσ ⟨i, by simpa [colsOf] using hi⟩⟩
    · exact List.nodup_ofFn.mpr (fun i j h => σ.injective (Fin.ext h))
    · simp only [colsOf, List.mem_ofFn] at hj
      obtain ⟨i, rfl⟩ := hj
      simp
    · rw [hdrop]; simp [List.mem_replicate]
    · rw [colUsed_of_take htake hcols hk]
      simp only [colsOf, List.mem_ofFn]
      obtain ⟨i, hi⟩ := σ.surjective ⟨k, hk⟩
      exact ⟨i, by simp [hi]⟩

open MetaMathlibExt BitstringEncoding

-- For dimension $0$, a certificate is accepted exactly when the entry string is empty and the
-- certificate has no `true`.
theorem target_zero (E w : List Bool) : Target 0 E w ↔ E = [] ∧ true ∉ w := by
  constructor
  · rintro ⟨hE, σ, -, hw⟩
    refine ⟨List.length_eq_zero_iff.mp (by simpa using hE), fun h => ?_⟩
    rw [hw] at h
    simp [cert, colsOf, List.mem_replicate] at h
  · rintro ⟨rfl, hw⟩
    refine ⟨rfl, 1, fun i => i.elim0, ?_⟩
    simp only [cert, colsOf, List.ofFn_zero, List.map_nil, List.flatten_nil, List.nil_append,
      Nat.mul_zero, Nat.sub_zero]
    exact eq_replicate_false.mp hw

-- For dimension $0$ (empty marker and used-column vector), loop B run $N \ge |E|$ times reaches an
-- accepted state exactly when the certificate is accepted for dimension $0$.
theorem loopB_accept_zero (E w : List Bool) (N : ℕ) (hN : E.length ≤ N) :
    accept (absB^[N] ⟨[], E, w, [], [], true, false⟩) = true ↔ Target 0 E w := by
  rw [target_zero]
  cases E with
  | nil =>
    rw [absB_iterate_fix _ rfl]
    simp [accept]
  | cons e E =>
    have h1 : (absB ⟨[], e :: E, w, [], [], true, false⟩).ok = false := by
      simp [absB, flagsB]
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Function.iterate_succ_apply]
    simp [accept, absB_iterate_ok_false _ h1]

-- The raw form of a verifier state is at least as long as its entry string.
theorem length_encode_ge (st : St) : st.E.length ≤ (encode st).length := by
  simp only [encode, encC_cons, encC_nil, length_enc, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons, List.map_map]
  have : st.E.length ≤ (st.E.map (rl ∘ some)).sum := by
    induction st.E with
    | nil => simp
    | cons b l ih => simp [rl] at ih ⊢; omega
  omega

theorem rawA_iterate (st : St) (k : ℕ) : rawA^[k] (encode st) = encode (absA^[k] st) := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, rawA_encode, ih, Function.iterate_succ_apply]

theorem rawB_iterate (st : St) (k : ℕ) : rawB^[k] (encode st) = encode (absB^[k] st) := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, rawB_encode, ih, Function.iterate_succ_apply]

-- The bits "$t + 1 = L + 1$" for $t < L + 1$ form the row marker `zrow L`.
theorem range_map_eq_zrow (L : ℕ) :
    (List.range (L + 1)).map (fun t => decide (t + 1 = L + 1)) = zrow L := by
  apply List.ext_getElem (by simp [zrow])
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, zrow]
  rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | rfl
  · rw [List.getElem_append_left (by simpa using h)]
    simp; omega
  · rw [List.getElem_append_right (by simp)]
    simp

-- The core of the verifier with explicit loop lengths. The raw initial scan, then $N_A$ raw
-- counting steps, then $N_B$ raw entry steps, then the raw final check.
def coreN (NA NB : ℕ) (s : List Bool) : List Bool :=
  rawF (rawB^[NB] (rawA^[NA] (raw1 s)))

-- The core accepts the padded permutation matrices. Let `nb` be a bit string, `bs` a list of
-- bit strings each `[]` or `[true]`, $w$ a bit string with $|bs| \le |w|$, and $s$ the
-- self-delimited form of the matrix input of `nb` and `bs` followed by the self-delimited form of
-- $w$. If $N_A$ is at least the length of the raw initial scan of $s$ and $N_B$ at least the length
-- of the result of $N_A$ raw counting steps on it, then `coreN` $N_A$ $N_B$ $s$ is
-- $[\mathrm{true}]$ exactly when `Target n E w` holds for the binary value $n$ of `nb` and the
-- entry bits $E$ of `bs` (`true` for `[true]`, `false` for `[]`).
theorem coreN_spec (nb : List Bool) (bs : List (List Bool)) (hbs : ∀ b ∈ bs, b = [] ∨ b = [true])
    (w : List Bool) (hw : bs.length ≤ w.length) (NA NB : ℕ)
    (hNA : (raw1 (delimit (delimit nb ++ (bs.map delimit).flatten) ++ delimit w)).length ≤ NA)
    (hNB : (rawA^[NA] (raw1 (delimit (delimit nb ++ (bs.map delimit).flatten) ++
      delimit w))).length ≤ NB) :
    coreN NA NB (delimit (delimit nb ++ (bs.map delimit).flatten) ++ delimit w) = [true] ↔
      Target (Computability.decodeNat nb) (bs.map fun b => !b.isEmpty) w := by
  set E := bs.map fun b => !b.isEmpty with hE
  set n := Computability.decodeNat nb with hn
  have hEw : E.length ≤ w.length := by simp [hE, hw]
  rw [coreN, raw1_delimit nb bs hbs w] at *
  rw [rawA_iterate] at *
  set st0 : St := ⟨canon nb, E, w, [], [], true, false⟩
  have hv : val st0.c = n := by simp [st0, hn, decodeNat_eq_val]
  have hE0 : E.length ≤ NA := (length_encode_ge st0).trans hNA
  by_cases hnA : n ≤ NA
  · obtain ⟨c', hc', hv', he⟩ := absA_run st0 (canon_canon nb) n (by omega)
    have hc0 : c' = [] := (val_eq_zero hc').mp (by omega)
    have hfix : absA^[NA] st0 = absA^[n] st0 := by
      rw [show NA = (NA - n) + n by omega, Function.iterate_add_apply, he,
        absA_iterate_fix _ hc0, ← he]
    rw [hfix, he] at hNB ⊢
    rw [rawB_iterate, rawF_encode, List.cons.injEq, and_iff_left rfl]
    have hNB' : E.length ≤ NB := (length_encode_ge _).trans hNB
    simp only [hc0, hv, st0, List.nil_append]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]
      simpa using loopB_accept_zero E w NB hNB'
    · obtain ⟨L, hL⟩ : ∃ L, n = L + 1 := ⟨n - 1, by omega⟩
      rw [hL, range_map_eq_zrow, loopB_accept L E w hEw NB hNB', rows_target _ E w hEw]
  · have hc : (absA^[NA] st0).c ≠ [] := by
      obtain ⟨c', hc', hv', he⟩ := absA_run st0 (canon_canon nb) NA (by omega)
      rw [he]
      intro h
      simp only at h
      rw [h] at hv'
      simp [val] at hv'
      omega
    rw [rawB_iterate, rawF_encode, List.cons.injEq, and_iff_left rfl]
    constructor
    · intro h
      exfalso
      simp only [accept, decide_eq_true_eq, absB_iterate_c] at h
      exact hc h.1
    · rintro ⟨hEn, -⟩
      exfalso
      have : n ≤ n * n := Nat.le_mul_self n
      omega

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership
