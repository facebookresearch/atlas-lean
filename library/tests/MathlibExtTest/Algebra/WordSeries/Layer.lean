/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.WordSeries.Layer

open WordSeries

-- Equal orders: no intervening letters are available between the two cuts.
example (a b c d : Series) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : a * b = c * d) (he : a.ord = c.ord) :
    ∃ e : Series, ∀ w : Word, w.length = a.ord → c.coeff w = (a * e).coeff w := by
  obtain ⟨e, hx⟩ := Series.improve ha hb hc hd h he.le
  refine ⟨e, fun w hw => ?_⟩
  simpa only [Series.sub_coeff, sub_eq_zero] using hx w (by omega)
