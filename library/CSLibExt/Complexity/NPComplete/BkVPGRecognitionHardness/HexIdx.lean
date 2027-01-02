/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Hex
public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Between

/-!
# Hex for two interleaved pairs of points on a loop

`hex_loop` stated with the chord running from the first point of a simple loop to its `j`-th point,
and the crossing path from a point strictly between them to a point after the `j`-th. A simple loop
stays one, with the same winding numbers, when it starts at another of its points; so if a loop is
cut into four consecutive pieces, a chord from the second piece to the fourth and a path from the
first piece to the third share an inner point, provided both run on the same side of the loop.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

private theorem isChain_of_simpleLoop {L : List (ℕ × ℕ)}
    (h : SimpleLoop L) : L.IsChain GridAdj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hl : L ≠ [] := by intro h'; have := h.three; simp [h'] at this
  have := h.adj _ ((mem_csteps_iff hl).mpr ⟨i, by omega, rfl⟩)
  simp only at this
  have e : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hi
  simpa [e] using this

private theorem close_adj {L : List (ℕ × ℕ)} (h : SimpleLoop L) (hn : 0 < L.length) :
    GridAdj (L[L.length - 1]'(by omega)) (L[0]'hn) := by
  have hl : L ≠ [] := by intro h'; simp [h'] at hn
  have := h.adj _ ((mem_csteps_iff hl).mpr ⟨L.length - 1, by omega, rfl⟩)
  simp only at this
  have e : (L.length - 1 + 1) % L.length = 0 := by
    rw [Nat.sub_add_cancel hn, Nat.mod_self]
  simpa [e] using this

/- Hex inside a simple loop, with the chord starting at the first point of the loop. -/
private theorem hex_idx {L : List (ℕ × ℕ)} (h : SimpleLoop L) {j : ℕ} (hj0 : 0 < j)
    (hjn : j < L.length)
    {N : List (ℕ × ℕ)} (hN : N ≠ [])
    (hPc : ((L[0]'(by omega)) :: N ++ [L[j]]).IsChain GridAdj)
    (hNin : ∀ c ∈ N, c ∉ L ∧ wind (csteps L) ((c.1 : ℤ), (c.2 : ℤ)) ≠ 0)
    {a b : ℕ} (ha0 : 0 < a) (haj : a < j) (hjb : j < b) (hbn : b < L.length)
    {M : List (ℕ × ℕ)} (hM : M ≠ []) (hQc : (L[a] :: M ++ [L[b]]).IsChain GridAdj)
    (hMin : ∀ c ∈ M, c ∉ L ∧ wind (csteps L) ((c.1 : ℤ), (c.2 : ℤ)) ≠ 0)
    (hdisj : ∀ c ∈ M, c ∉ N) : False := by
  have hn : 0 < L.length := by omega
  have hLc := isChain_of_simpleLoop h
  set A := L.take (j + 1)
  set B := L.drop j ++ [L[0]]
  have hAlen : A.length = j + 1 := by simp [A]; omega
  have hAne : A ≠ [] := by intro e; simp [e] at hAlen
  have hΓ : csteps L = steps A ++ steps B := by
    have hdl : A.dropLast ++ B = L ++ L.take 1 := by
      have e1 : A.dropLast = L.take j := by
        simp only [A, List.dropLast_eq_take, List.length_take, List.take_take]
        congr 1; omega
      rw [e1, ← List.append_assoc, List.take_append_drop, List.take_one,
        List.head?_eq_getElem?, List.getElem?_eq_getElem hn]
      rfl
    unfold csteps
    rw [← hdl, steps_dropLast_append hAne]
    simp only [A, B, List.getLast?_take, List.head?_append, List.head?_drop]
    simp [show j < L.length from hjn]
  refine hex_loop h (A := A) (B := B) (p := L[0]) (p' := L[j]) (List.Perm.of_eq hΓ) ?_ ?_ ?_ ?_
    (hLc.take _) ?_ (fun c hc => List.mem_of_mem_take hc) ?_ hN hPc hNin hM hQc
    (List.getElem_mem _) (List.getElem_mem _) ?_ ?_ hMin hdisj
  · rw [List.head?_eq_getElem?, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hn]
  · simp [A, List.getLast?_take, List.getElem?_eq_getElem hjn]
  · simp [B, List.head?_drop, List.getElem?_eq_getElem hjn]
  · simp [B]
  · simp only [B]
    refine List.isChain_append.mpr ⟨hLc.drop _, by simp, ?_⟩
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    rw [List.getLast?_drop, ite_eq_right (by omega), List.getLast?_eq_getElem?] at hx
    simp only [Option.mem_def, List.getElem?_eq_getElem (show L.length - 1 < L.length by omega),
      Option.some.injEq] at hx
    subst hx
    exact close_adj h hn
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact List.mem_of_mem_drop hc
    · simp only [List.mem_singleton] at hc; subst hc; exact List.getElem_mem _
  · intro hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hq
      rw [List.getElem_drop] at hke
      have := (List.Nodup.getElem_inj_iff h.nodup).mp hke
      simp at hk; omega
    · simp only [List.mem_singleton] at hq
      have := (List.Nodup.getElem_inj_iff h.nodup).mp hq
      omega
  · intro hq
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hq
    rw [List.getElem_take] at hke
    have := (List.Nodup.getElem_inj_iff h.nodup).mp hke
    simp [A] at hk; omega

/- Hex outside a simple loop, with the chord starting at the first point of the loop. -/
private theorem hex_idx_out {L : List (ℕ × ℕ)} (h : SimpleLoop L) {j : ℕ} (hj0 : 0 < j)
    (hjn : j < L.length)
    {N : List (ℕ × ℕ)} (hN : N ≠ [])
    (hPc : ((L[0]'(by omega)) :: N ++ [L[j]]).IsChain GridAdj)
    (hNin : ∀ c ∈ N, c ∉ L ∧ wind (csteps L) ((c.1 : ℤ), (c.2 : ℤ)) = 0)
    {a b : ℕ} (ha0 : 0 < a) (haj : a < j) (hjb : j < b) (hbn : b < L.length)
    {M : List (ℕ × ℕ)} (hM : M ≠ []) (hQc : (L[a] :: M ++ [L[b]]).IsChain GridAdj)
    (hMin : ∀ c ∈ M, c ∉ L ∧ wind (csteps L) ((c.1 : ℤ), (c.2 : ℤ)) = 0)
    (hdisj : ∀ c ∈ M, c ∉ N) : False := by
  have hn : 0 < L.length := by omega
  have hLc := isChain_of_simpleLoop h
  set A := L.take (j + 1)
  set B := L.drop j ++ [L[0]]
  have hAlen : A.length = j + 1 := by simp [A]; omega
  have hAne : A ≠ [] := by intro e; simp [e] at hAlen
  have hΓ : csteps L = steps A ++ steps B := by
    have hdl : A.dropLast ++ B = L ++ L.take 1 := by
      have e1 : A.dropLast = L.take j := by
        simp only [A, List.dropLast_eq_take, List.length_take, List.take_take]
        congr 1; omega
      rw [e1, ← List.append_assoc, List.take_append_drop, List.take_one,
        List.head?_eq_getElem?, List.getElem?_eq_getElem hn]
      rfl
    unfold csteps
    rw [← hdl, steps_dropLast_append hAne]
    simp only [A, B, List.getLast?_take, List.head?_append, List.head?_drop]
    simp [show j < L.length from hjn]
  refine hex_loop_out h (A := A) (B := B) (p := L[0]) (p' := L[j]) (List.Perm.of_eq hΓ) ?_ ?_ ?_ ?_
    (hLc.take _) ?_ (fun c hc => List.mem_of_mem_take hc) ?_ hN hPc hNin hM hQc
    (List.getElem_mem _) (List.getElem_mem _) ?_ ?_ hMin hdisj
  · rw [List.head?_eq_getElem?, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hn]
  · simp [A, List.getLast?_take, List.getElem?_eq_getElem hjn]
  · simp [B, List.head?_drop, List.getElem?_eq_getElem hjn]
  · simp [B]
  · simp only [B]
    refine List.isChain_append.mpr ⟨hLc.drop _, by simp, ?_⟩
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    rw [List.getLast?_drop, ite_eq_right (by omega), List.getLast?_eq_getElem?] at hx
    simp only [Option.mem_def, List.getElem?_eq_getElem (show L.length - 1 < L.length by omega),
      Option.some.injEq] at hx
    subst hx
    exact close_adj h hn
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact List.mem_of_mem_drop hc
    · simp only [List.mem_singleton] at hc; subst hc; exact List.getElem_mem _
  · intro hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hq
      rw [List.getElem_drop] at hke
      have := (List.Nodup.getElem_inj_iff h.nodup).mp hke
      simp at hk; omega
    · simp only [List.mem_singleton] at hq
      have := (List.Nodup.getElem_inj_iff h.nodup).mp hq
      omega
  · intro hq
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hq
    rw [List.getElem_take] at hke
    have := (List.Nodup.getElem_inj_iff h.nodup).mp hke
    simp [A] at hk; omega

/-! ### A loop cut into four pieces -/

private theorem csteps_rotate {L : List (ℕ × ℕ)} (hl : L ≠ []) (i : ℕ) :
    csteps (L.rotate i) = (csteps L).rotate i := by
  have hl' : L.rotate i ≠ [] := by simpa using hl
  have hn : 0 < L.length := List.length_pos_iff.mpr hl
  rw [csteps_eq_ofFn hl', csteps_eq_ofFn hl]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  rw [List.getElem_rotate]
  simp only [List.getElem_ofFn, List.getElem_rotate, List.length_rotate, List.length_ofFn,
    Prod.mk.injEq]
  constructor
  · rfl
  · congr 1
    simp only [Fin.val_cast]
    rw [Nat.add_mod ((k + 1) % L.length) i, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod ((k + i) % L.length) 1, Nat.mod_mod, ← Nat.add_mod,
      show k + i + 1 = k + 1 + i by omega]

private theorem simpleLoop_rotate {L : List (ℕ × ℕ)} (h : SimpleLoop L) (i : ℕ) :
    SimpleLoop (L.rotate i) := by
  have hl : L ≠ [] := by intro h'; have := h.three; simp [h'] at this
  refine ⟨by simpa using h.three, (List.rotate_perm L i).nodup_iff.mpr h.nodup, fun e he => ?_⟩
  rw [csteps_rotate hl, (List.rotate_perm _ _).mem_iff] at he
  exact h.adj e he

private theorem wind_rotate {L : List (ℕ × ℕ)} (hl : L ≠ []) (i : ℕ) (f : ℤ × ℤ) :
    wind (csteps (L.rotate i)) f = wind (csteps L) f := by
  unfold wind
  rw [csteps_rotate hl]
  exact ((List.rotate_perm _ _).map _).sum_eq

private theorem idx_mid {L A B C : List (ℕ × ℕ)} (e : L = A ++ B ++ C) {c : ℕ × ℕ} (h : c ∈ B) :
    ∃ m, ∃ hm : m < L.length, A.length ≤ m ∧ m < A.length + B.length ∧ L[m] = c := by
  subst e
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp h
  refine ⟨A.length + m, by simp; omega, by omega, by omega, ?_⟩
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

private theorem reverse_chain {p p' : ℕ × ℕ} {M : List (ℕ × ℕ)}
    (h : (p :: M ++ [p']).IsChain GridAdj) :
    (p' :: M.reverse ++ [p]).IsChain GridAdj := by
  have := List.isChain_reverse.mpr (h.imp fun a b hab =>
    (by simp only [GridAdj] at hab ⊢; omega : GridAdj b a))
  simpa using this

/- **Hex for a loop cut into four pieces.** If a simple loop is the concatenation of four lists,
a chord inside from a point of the second to a point of the fourth and a path inside from a point of
the first to a point of the third share an inner point. -/
theorem hex4 {L1 L2 L3 L4 : List (ℕ × ℕ)} (h : SimpleLoop (L1 ++ L2 ++ L3 ++ L4))
    {p p' q q' : ℕ × ℕ} (hq : q ∈ L1) (hp : p ∈ L2) (hq' : q' ∈ L3) (hp' : p' ∈ L4)
    {N : List (ℕ × ℕ)} (hN : N ≠ []) (hPc : (p :: N ++ [p']).IsChain GridAdj)
    (hNin : ∀ c ∈ N, c ∉ L1 ++ L2 ++ L3 ++ L4 ∧
      wind (csteps (L1 ++ L2 ++ L3 ++ L4)) ((c.1 : ℤ), (c.2 : ℤ)) ≠ 0)
    {M : List (ℕ × ℕ)} (hM : M ≠ []) (hQc : (q :: M ++ [q']).IsChain GridAdj)
    (hMin : ∀ c ∈ M, c ∉ L1 ++ L2 ++ L3 ++ L4 ∧
      wind (csteps (L1 ++ L2 ++ L3 ++ L4)) ((c.1 : ℤ), (c.2 : ℤ)) ≠ 0)
    (hdisj : ∀ c ∈ M, c ∉ N) : False := by
  set L := L1 ++ L2 ++ L3 ++ L4 with hL
  have hl : L ≠ [] := by intro h'; have := h.three; simp [h'] at this
  have e1 : L = [] ++ L1 ++ (L2 ++ L3 ++ L4) := by simp [L]
  have e2 : L = L1 ++ L2 ++ (L3 ++ L4) := by simp [L]
  have e3 : L = (L1 ++ L2) ++ L3 ++ L4 := by simp [L]
  have e4 : L = (L1 ++ L2 ++ L3) ++ L4 ++ [] := by simp [L]
  obtain ⟨iq, hiq, -, hiq1, hiqe⟩ := idx_mid e1 hq
  obtain ⟨ip, hip, hip0, hip1, hipe⟩ := idx_mid e2 hp
  obtain ⟨iq', hiq', hiq'0, hiq'1, hiq'e⟩ := idx_mid e3 hq'
  obtain ⟨ip', hip', hip'0, hip'1, hip'e⟩ := idx_mid e4 hp'
  simp only [List.length_nil, List.length_append, zero_add]
    at hiq1 hip0 hip1 hiq'0 hiq'1 hip'0 hip'1
  set n := L.length with hn
  have hnL : n = L1.length + L2.length + L3.length + L4.length := by
    simp only [n, L, List.length_append]
  -- rotate so that `p` comes first
  set L' := L.rotate ip
  have h' : SimpleLoop L' := simpleLoop_rotate h ip
  have hlen : L'.length = n := List.length_rotate ..
  have get' : ∀ m (hm : m < n) k (hk : k < n), (m + ip) % n = k →
      L'[m]'(by omega) = L[k]'(by omega) := by
    intro m hm k hk e
    subst e
    simp [L', List.getElem_rotate, n]
  have mem' : ∀ c, c ∈ L' ↔ c ∈ L := fun c => (List.rotate_perm L ip).mem_iff
  have wind' : ∀ f, wind (csteps L') f = wind (csteps L) f := wind_rotate hl ip
  have g0 : L'[0]'(by omega) = p :=
    (get' 0 (by omega) ip hip (by simp [Nat.mod_eq_of_lt hip])).trans hipe
  have gj : L'[ip' - ip]'(by omega) = p' :=
    (get' _ (by omega) ip' hip' (by rw [show ip' - ip + ip = ip' by omega,
      Nat.mod_eq_of_lt hip'])).trans hip'e
  have ga : L'[iq' - ip]'(by omega) = q' :=
    (get' _ (by omega) iq' hiq' (by rw [show iq' - ip + ip = iq' by omega,
      Nat.mod_eq_of_lt hiq'])).trans hiq'e
  have gb : L'[iq + n - ip]'(by omega) = q :=
    (get' _ (by omega) iq hiq (by rw [show iq + n - ip + ip = iq + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hiq])).trans hiqe
  refine hex_idx h' (j := ip' - ip) (by omega) (by omega) hN (by rw [g0, gj]; exact hPc)
    (fun c hc => ?_) (a := iq' - ip) (b := iq + n - ip) (by omega) (by omega) (by omega)
    (by omega) (M := M.reverse) (by simpa using hM) (by rw [ga, gb]; exact reverse_chain hQc)
    (fun c hc => ?_) (fun c hc => hdisj c (List.mem_reverse.mp hc))
  · obtain ⟨h1, h2⟩ := hNin c hc
    exact ⟨fun h3 => h1 ((mem' c).mp h3), by rw [wind']; exact h2⟩
  · obtain ⟨h1, h2⟩ := hMin c (List.mem_reverse.mp hc)
    exact ⟨fun h3 => h1 ((mem' c).mp h3), by rw [wind']; exact h2⟩

/- **Outside Hex for a loop cut into four pieces.** If a simple loop is the concatenation of four
lists, a chord outside from a point of the second to a point of the fourth and a path outside from a
point of the first to a point of the third share an inner point. -/
theorem hex4_out {L1 L2 L3 L4 : List (ℕ × ℕ)} (h : SimpleLoop (L1 ++ L2 ++ L3 ++ L4))
    {p p' q q' : ℕ × ℕ} (hq : q ∈ L1) (hp : p ∈ L2) (hq' : q' ∈ L3) (hp' : p' ∈ L4)
    {N : List (ℕ × ℕ)} (hN : N ≠ []) (hPc : (p :: N ++ [p']).IsChain GridAdj)
    (hNin : ∀ c ∈ N, c ∉ L1 ++ L2 ++ L3 ++ L4 ∧
      wind (csteps (L1 ++ L2 ++ L3 ++ L4)) ((c.1 : ℤ), (c.2 : ℤ)) = 0)
    {M : List (ℕ × ℕ)} (hM : M ≠ []) (hQc : (q :: M ++ [q']).IsChain GridAdj)
    (hMin : ∀ c ∈ M, c ∉ L1 ++ L2 ++ L3 ++ L4 ∧
      wind (csteps (L1 ++ L2 ++ L3 ++ L4)) ((c.1 : ℤ), (c.2 : ℤ)) = 0)
    (hdisj : ∀ c ∈ M, c ∉ N) : False := by
  set L := L1 ++ L2 ++ L3 ++ L4 with hL
  have hl : L ≠ [] := by intro h'; have := h.three; simp [h'] at this
  have e1 : L = [] ++ L1 ++ (L2 ++ L3 ++ L4) := by simp [L]
  have e2 : L = L1 ++ L2 ++ (L3 ++ L4) := by simp [L]
  have e3 : L = (L1 ++ L2) ++ L3 ++ L4 := by simp [L]
  have e4 : L = (L1 ++ L2 ++ L3) ++ L4 ++ [] := by simp [L]
  obtain ⟨iq, hiq, -, hiq1, hiqe⟩ := idx_mid e1 hq
  obtain ⟨ip, hip, hip0, hip1, hipe⟩ := idx_mid e2 hp
  obtain ⟨iq', hiq', hiq'0, hiq'1, hiq'e⟩ := idx_mid e3 hq'
  obtain ⟨ip', hip', hip'0, hip'1, hip'e⟩ := idx_mid e4 hp'
  simp only [List.length_nil, List.length_append, zero_add]
    at hiq1 hip0 hip1 hiq'0 hiq'1 hip'0 hip'1
  set n := L.length with hn
  have hnL : n = L1.length + L2.length + L3.length + L4.length := by
    simp only [n, L, List.length_append]
  -- rotate so that `p` comes first
  set L' := L.rotate ip
  have h' : SimpleLoop L' := simpleLoop_rotate h ip
  have hlen : L'.length = n := List.length_rotate ..
  have get' : ∀ m (hm : m < n) k (hk : k < n), (m + ip) % n = k →
      L'[m]'(by omega) = L[k]'(by omega) := by
    intro m hm k hk e
    subst e
    simp [L', List.getElem_rotate, n]
  have mem' : ∀ c, c ∈ L' ↔ c ∈ L := fun c => (List.rotate_perm L ip).mem_iff
  have wind' : ∀ f, wind (csteps L') f = wind (csteps L) f := wind_rotate hl ip
  have g0 : L'[0]'(by omega) = p :=
    (get' 0 (by omega) ip hip (by simp [Nat.mod_eq_of_lt hip])).trans hipe
  have gj : L'[ip' - ip]'(by omega) = p' :=
    (get' _ (by omega) ip' hip' (by rw [show ip' - ip + ip = ip' by omega,
      Nat.mod_eq_of_lt hip'])).trans hip'e
  have ga : L'[iq' - ip]'(by omega) = q' :=
    (get' _ (by omega) iq' hiq' (by rw [show iq' - ip + ip = iq' by omega,
      Nat.mod_eq_of_lt hiq'])).trans hiq'e
  have gb : L'[iq + n - ip]'(by omega) = q :=
    (get' _ (by omega) iq hiq (by rw [show iq + n - ip + ip = iq + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hiq])).trans hiqe
  refine hex_idx_out h' (j := ip' - ip) (by omega) (by omega) hN (by rw [g0, gj]; exact hPc)
    (fun c hc => ?_) (a := iq' - ip) (b := iq + n - ip) (by omega) (by omega) (by omega)
    (by omega) (M := M.reverse) (by simpa using hM) (by rw [ga, gb]; exact reverse_chain hQc)
    (fun c hc => ?_) (fun c hc => hdisj c (List.mem_reverse.mp hc))
  · obtain ⟨h1, h2⟩ := hNin c hc
    exact ⟨fun h3 => h1 ((mem' c).mp h3), by rw [wind']; exact h2⟩
  · obtain ⟨h1, h2⟩ := hMin c (List.mem_reverse.mp hc)
    exact ⟨fun h3 => h1 ((mem' c).mp h3), by rw [wind']; exact h2⟩

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
