/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Apéry binomial sums: definitions

The definitions used by the statements of `WantedExt.NumberTheory.OeisA357506Wanted`,
`WantedExt.NumberTheory.OeisA357958Wanted` and `WantedExt.NumberTheory.OeisA357960Wanted`, moved
here unchanged from the former `WantedExt.NumberTheory.AperySumsWanted` so that their proofs can
import them.

Kept word for word from the former `WantedExt.NumberTheory.AperySumsWanted`: the comments before
`module` and the module documentation below. They describe that module; any statement they record
as deferred there is not proved here.
-/

@[expose] public section

/-!
# Apéry binomial sums

These two finite sums are the source constructions for A005258 and A005259.
The archived OEIS sources and original code citations are recorded with their consumers.
They are definitions of arithmetic sequences; no conjecture or proof is asserted here.

Sequence references: https://oeis.org/A005258 and https://oeis.org/A005259.
Full original code citations and credits accompany their consumers in `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `AperySums-SOURCES.md` (kept in pull request #15683):

* https://archive.mpim-bonn.mpg.de/id/eprint/860/
* https://arxiv.org/abs/1310.4131
* https://arxiv.org/abs/1310.8635
* https://arxiv.org/abs/1409.3820
* https://arxiv.org/abs/1412.6508
* https://arxiv.org/abs/1507.03227
* https://arxiv.org/abs/1602.06445
* https://arxiv.org/abs/1603.04187
* https://arxiv.org/abs/1803.10051
* https://arxiv.org/abs/1803.11442
* https://arxiv.org/abs/2004.07172
* https://arxiv.org/abs/2102.11839
* https://arxiv.org/abs/2302.00757
* https://arxiv.org/abs/2609.29910
* https://arxiv.org/abs/math.CO/0407326
* https://arxiv.org/abs/math/0409023
* https://cs.uwaterloo.ca/journals/JIS/VOL11/Elsner/elsner7.html
* https://cs.uwaterloo.ca/journals/JIS/VOL8/Tzermias/tzermias5.html
* https://doi.org/10.1007/BF01445211
* https://doi.org/10.1007/s11139-011-9357-3
* https://doi.org/10.1007/s40993-016-0036-8
* https://doi.org/10.1016/0022-314X%2887%2990025-4
* https://doi.org/10.1016/S0196-8858%2803%2900016-2
* https://doi.org/10.5281/zenodo.23113395
* https://doi.org/10.5281/zenodo.23463827
* https://doi.org/10.5281/zenodo.23465756
* https://doi.org/10.5281/zenodo.23469306
* https://doi.org/10.5281/zenodo.23484169
* https://doi.org/10.5281/zenodo.23488502
* https://doi.org/10.7546/nntdm.2025.31.3.646-657
* https://gallica.bnf.fr/ark:/12148/bpt6k5543443c/f31.item
* https://mathworld.wolfram.com/AperyNumber.html
* https://oeis.org/wiki/User:Vaclav_Kotesovec
* https://people.mpim-bonn.mpg.de/zagier/files/tex/AperylikeRecEqs/fulltext.pdf
* https://plouffe.fr/OEIS/b005258.txt
* https://web.archive.org/web/20111001125958/http://www.ift.uni.wroc.pl/~mwolf/Poorten_MI_195_0.pdf
* https://www.fq.math.ca/Papers1/43-1/paper43-1-5.pdf
* https://www.fq.math.ca/Papers1/53-1/HirschhornConnection5272014.pdf
* https://www.mat.univie.ac.at/~slc/opapers/s29strehl.html
* https://www.numdam.org/book-part/AST_1979__61__11_0/
* https://www.numdam.org/item?id=GAU_1981-1982__9_1_A9_0
* https://arxiv.org/abs/0911.5665
* https://arxiv.org/abs/1008.2894
* https://arxiv.org/abs/1101.1946
* https://arxiv.org/abs/1112.1034
* https://arxiv.org/abs/1302.5089
* https://arxiv.org/abs/1401.0854
* https://arxiv.org/abs/1407.8222
* https://arxiv.org/abs/1605.00402
* https://arxiv.org/abs/1909.08983
* https://arxiv.org/abs/2005.04801
* https://arxiv.org/abs/2005.10733
* https://arxiv.org/abs/2409.06544
* https://arxiv.org/abs/math/0303066
* https://arxiv.org/abs/math/0407326
* https://citeseerx.ist.psu.edu/pdf/dfa9976c3141d5a40b1cf14231cbcbc85504b61e
* https://doi.org/10.1007/s00029-026-01190-6
* https://doi.org/10.1016/0012-365X%2894%2900118-3
* https://doi.org/10.1016/0022-314X%2882%2990071-3
* https://doi.org/10.1016/0022-314X%2885%2990047-2
* https://doi.org/10.1016/S0377-0427%2897%2900074-5
* https://doi.org/10.1016/j.cam.2005.10.010
* https://doi.org/10.1016/j.jnt.2005.06.005
* https://doi.org/10.1016/j.jnt.2012.05.014
* https://doi.org/10.1215/00277630-2817545
* https://doi.org/10.1515/9783110848632-029
* https://doi.org/10.2140/ant.2014.8.1985
* https://doi.org/10.37236/3412
* https://doi.org/10.5281/zenodo.23509820
* https://doi.org/10.5281/zenodo.23519883
* https://doi.org/10.7169/facm/2013.48.1.3
* https://mathoverflow.net/q/489184
* https://mathoverflow.net/questions/178790/a-conjectured-formula-for-ap%c3%a9ry-numbers
* https://maths.ucd.ie/~osburn/superdomb.pdf
* https://mathworld.wolfram.com/SchmidtsProblem.html
* https://mathworld.wolfram.com/StrehlIdentities.html
* https://mwolf.pracownicy.uksw.edu.pl/Poorten_MI_195_0.pdf
* https://someclassicalmaths.files.wordpress.com/2011/10/apery-1981-paper.pdf
* https://web.archive.org/web/20040405052230/http://www-centre.mpce.mq.edu.au/alfpapers/a084.pdf
* https://web.archive.org/web/20150911173217/http://mathforum.org/kb/message.jspa?messageID=3704516&tstart=0
* https://www.numdam.org/item/?id=GAU_1981-1982__9_1_A9_0
* https://www.numdam.org/item/JTNB_2015__27_1_245_0/
* https://www.researchgate.net/profile/F-Beukers/publication/27708775 (not read; unverified)
* https://www.youtube.com/watch?v=4eGnSQR39LE
-/

namespace MathlibExt.NumberTheory.AperySumsWanted

/-- Σ_{k=0}^{n} C(n,k)²·C(n+k,k) (OEIS A005258). -/
def aperyZetaTwo (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * (n + k).choose k

/-- Σ_{k=0}^{n} C(n,k)²·C(n+k,k)² (OEIS A005259). -/
def aperyZetaThree (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * ((n + k).choose k) ^ 2

end MathlibExt.NumberTheory.AperySumsWanted
