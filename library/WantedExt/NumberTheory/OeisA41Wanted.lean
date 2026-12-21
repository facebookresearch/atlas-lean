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

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Proper powers among partition numbers

OEIS A000041; the source conjecture is credited to Zhi-Wei Sun.
Proper powers require both base and exponent greater than one.
The source is the archived OEIS entry at its pinned revision. The proposition is
unproved and supplies no proof credit. Source descriptions and citations are newly
written; complete quotation evidence, status qualifications and source hashes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15687):

* https://oeis.org/A000041
* http://cobweb.cs.uga.edu/~rwr/STUDENTS/hcao.html
* http://ecs.inria.fr/services/structure?nbr=61
* http://ecs.inria.fr/services/structure?nbr=74
* http://felix.unife.it/Root/d-Mathematics/d-Number-theory/b-Partitions
* http://fredrikj.net/math/nist.pdf
* http://home.dimacs.rutgers.edu/~asills/Durfee/CholiySillsRevAOC.pdf
* http://klein.math.okstate.edu/~wrightd/4713/nt_essay/node14.html
* http://math.la.asu.edu/~sf2000/kono.pdf
* http://my.tbaytel.net/~forslund/partitio.html
* http://wsgfl.westsussex.gov.uk/maths/Ramanujan.htm
* http://www-ang.kfunigraz.ac.at/~fripert/fga/k1partn.html
* http://www.alexhealy.net/papers/math192.pdf
* http://www.ams.org/mathscinet-getitem?mr=2467361
* http://www.asahi-net.or.jp/~KC2H-MSM/mathland/part
* http://www.btinternet.com/~se16/js/partitions.htm
* http://www.cs.bsu.edu/homepages/hfischer/Journal/01-01/savic.pdf
* http://www.geo.de/GEO/wissenschaft_natur/technik/2000_11_GEO_11_zahlenspalterei/
* http://www.imsc.res.in/~rao/ramanujan/CamUnivCpapers/Cpaper25/page1.htm
* http://www.imsc.res.in/~rao/ramanujan/CamUnivCpapers/Cpaper28/page1.htm
* http://www.imsc.res.in/~rao/ramanujan/CamUnivCpapers/Cpaper30/page1.htm
* http://www.imsc.res.in/~rao/ramanujan/CamUnivCpapers/Cpaper31/page1.htm
* http://www.math.bas.bg/infres/MathBalk/MB-22/MB-22-101-119.pdf
* http://www.math.ksu.edu/~jasonr/Solutions4.pdf
* http://www.math.ksu.edu/~jasonr/book4.pdf
* http://www.math.niu.edu/~rusin/known-math/95/partitions
* http://www.math.temple.edu/~melkamu/html/partition.pdf
* http://www.math.uiuc.edu/~berndt/articles/partitions2.pdf
* http://www.math.wisc.edu/~ono/reprints/044.pdf
* http://www.mathcs.emory.edu/~ono/publications-cv/pdfs/134.pdf
* http://www.mathematik.tu-darmstadt.de/fbereiche/AlgGeoFA/staff/bruinier/publications/ramapofn125.pdf
* http://www.numericana.com/answer/numbers.htm#partitions
* http://www.numericana.com/data/partition.htm
* http://www.pnas.org/cgi/reprint/22/11/654.pdf
* http://www.sciencenews.org/20000617/bob10.asp
* http://www.sciencenews.org/articles/20050618/bob9.asp
* http://www.ucbcba.edu.bo/Publicaciones/revistas/actanova/documentos/v4n1/v4.n1.Meijer.pdf
* http://www2.arnes.si/massvega/documents/ke-2003/Some-Results-on-Partitions.pdf
* http://www2.rowan.edu/mars/depts/math/HASSEN/NT/Playpart.html
* https://algo.inria.fr/flajolet/Publications/books.html
* https://archim.org.uk/eureka/archive/Eureka-8.pdf
* https://arxiv.org/abs/0909.2331
* https://arxiv.org/abs/1103.1585
* https://arxiv.org/abs/1106.2703
* https://arxiv.org/abs/1303.5595
* https://arxiv.org/abs/1310.7982
* https://arxiv.org/abs/1403.5664
* https://arxiv.org/abs/1508.03173
* https://arxiv.org/abs/1509.08708
* https://arxiv.org/abs/1612.05526
* https://arxiv.org/abs/1805.03346
* https://arxiv.org/abs/1808.08449
* https://arxiv.org/abs/1810.12701
* https://arxiv.org/abs/1903.10797
* https://arxiv.org/abs/1903.12526
* https://arxiv.org/abs/2002.06601
* https://arxiv.org/abs/2004.08901
* https://arxiv.org/abs/2205.13468
* https://arxiv.org/abs/2411.19208
* https://arxiv.org/abs/math-ph/0307033
* https://arxiv.org/abs/math/0008140
* https://arxiv.org/abs/math/0208050
* https://arxiv.org/abs/math/0401012
* https://arxiv.org/abs/math/0402439
* https://cecas.clemson.edu/~kevja/REU/2002/JDavisAndEPerez.pdf
* https://combos.org/part
* https://combos.org/part.html
* https://cs.uwaterloo.ca/journals/JIS/VOL26/Jha/jha25.pdf
* https://cs.uwaterloo.ca/journals/JIS/VOL3/groups.html
* https://cs.uwaterloo.ca/journals/JIS/VOL7/Pfeiffer/pfeiffer6.html
* https://doi.org/10.1006/jnth.1995.1027
* https://doi.org/10.1007/s10801-024-01318-x
* https://doi.org/10.1007/s11139-006-9576-1
* https://doi.org/10.1007/s11139-017-9988-0
* https://doi.org/10.1007/s11139-022-00653-6
* https://doi.org/10.1016/j.aim.2011.11.013
* https://doi.org/10.1023/A:1009828302300
* https://doi.org/10.1023/A:1011493128408
* https://doi.org/10.1073/pnas.0507844102
* https://doi.org/10.1073/pnas.191488598
* https://doi.org/10.1073/pnas.34.12.616
* https://doi.org/10.1088/0305-4470/28/5/013
* https://doi.org/10.1090/S0002-9939-2010-10577-4
* https://doi.org/10.1090/S0002-9947-1993-1094553-1
* https://doi.org/10.1090/S1079-6762-95-01005-5
* https://doi.org/10.1147/rd.45.0473
* https://doi.org/10.1186/s13660-017-1479-8
* https://doi.org/10.1307/mmj/1028998729
* https://doi.org/10.37236/1317
* https://doi.org/10.37236/1858
* https://doi.org/10.37236/2634
* https://doi.org/10.37236/3675
* https://doi.org/10.3934/era.2020057
* https://doi.org/10.5802/aif.714
* https://emis.dsd.sztaki.hu/journals/SLC/wpapers/s42berndt.html
* https://en.wikipedia.org/wiki/Integer_partition
* https://functions.wolfram.com/IntegerFunctions/PartitionsP/11
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/fc100open/Isolated/OeisA41.noPowerPartitionNumber.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/fc100open/Sources/OEIS/41.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/41.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjecturesForMathlib/Data/Nat/PerfectPower.lean
* https://math.mit.edu/~rstan/papers/comb.pdf
* https://mathworld.wolfram.com/Partition.html
* https://mathworld.wolfram.com/PartitionFunctionP.html
* https://mathworld.wolfram.com/RamanujansIdentity.html
* https://mathworld.wolfram.com/q-PochhammerSymbol.html
* https://matwbn.icm.edu.pl/ksiazki/aa/aa61/aa6126.pdf
* https://oeis.org/wiki/Sorting_numbers
* https://projecteuclid.org/euclid.em/1047674152
* https://pubmed.ncbi.nlm.nih.gov/11606715/
* https://ramanujan.sirinudi.org/Volumes/published/ram36.pdf
* https://web.archive.org/web/20011224145843/http://mathforum.org/dr.math/problems/huckin11.14.98.html
* https://web.archive.org/web/20011224151740/http://mathforum.org/dr.math/problems/partitions.html
* https://web.archive.org/web/20040903112006/http://www.imsc.res.in/~rao/ramanujan/CamUnivCpapers/Cpaper36/page33.htm
* https://web.archive.org/web/20070920114320/http://www.aarms.math.ca/ACMN/amof/e_partI.htm
* https://web.archive.org/web/20140705212501/http://www.artofproblemsolving.com/Resources/Papers/LaurendiPartitions.pdf
* https://web.archive.org/web/20160604023632/http://www.theory.cs.uvic.ca/tables/partitions.txt.gz
* https://web.archive.org/web/20170830011642/http://www.math.oregonstate.edu/~swisherh/LazarevMizuharaReid.pdf
* https://www.aimath.org//news/partition/folsom-kent-ono.pdf
* https://www.ams.org/notices/200109/fea-ahlgren.pdf
* https://www.convertit.com/Go/ConvertIt/Reference/AMS55.ASP
* https://www.findstat.org/CollectionsDatabase/IntegerPartitions/
* https://www.jjj.de/fxt/#fxtbook
* https://www.jstor.org/stable/2690190
* https://www.mat.univie.ac.at/~slc/opapers/s25andrews.html
* https://www.math.uni-bielefeld.de/~sillke/SEQUENCES/series011
* https://www.mathpages.com/home/kmath383.htm
* https://www.pyth.eu/uploads/user/ArchiefPDF/Pyth38-6.pdf
* https://www.research.ufl.edu/publications/explore/v05n2/math.html
* https://www.youtube.com/playlist?list=PL22w63XsKjqxGzgFLMZUw46BzanIKKYWG
* https://www.youtube.com/watch?v=NjCIq58rZ8I
* https://www.youtube.com/watch?v=aj4FozCSg8g
* https://www2.math.upenn.edu/~wilf/PIMS/PIMSLectures.pdf
-/

namespace MathlibExt.NumberTheory.OeisA41Wanted

/-- A proper natural-number power, with base and exponent both greater than one. -/
def IsProperNaturalPower (n : ℕ) : Prop := ∃ a m : ℕ, 1 < a ∧ 1 < m ∧ a ^ m = n

/-- The number of natural partitions, including the unique partition at zero. -/
def partitionNumber (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- Sun's conjecture (OEIS A000041, 2013): no partition number p(n) is a proper power a^m with a > 1
and m > 1. -/
def partition_numbers_not_proper_powers : Prop :=
  ∀ n : ℕ, ¬ IsProperNaturalPower (partitionNumber n)

/-- Sun's conjecture (OEIS A000041, 2013): no partition number p(n) is a proper power a^m with a > 1
and m > 1.

Moved from `OpenConjectures/NumberTheory/OeisA41`. -/
public theorem_wanted partition_numbers_not_proper_powers_holds : partition_numbers_not_proper_powers

end MathlibExt.NumberTheory.OeisA41Wanted
