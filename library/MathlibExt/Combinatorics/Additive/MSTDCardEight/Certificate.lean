/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MSTDCardEight.Core
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part01
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part02
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part03
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part04
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part05
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part06
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part07
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part08
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part09
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part10
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part11
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part12
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part13
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part14
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part15
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part16
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part17
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part18
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part19
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part20
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part21
import MathlibExt.Combinatorics.Additive.MSTDCardEight.Part22

/-!
# Exhaustive certificate for eight-point collision patterns

The unrestricted collision pattern of eight strictly ordered integer points is covered by the
certificate fragments.
-/

namespace MetaMathlibExt.MSTDCardEight

private noncomputable def fragment2739 : Cut 72057594037928001 1008806316531056572 :=
  .split 16 fragment1533 fragment2738

private noncomputable def fragment2740 : Cut 72057594037928001 1008806316531023804 :=
  .split 15 fragment1416 fragment2739

private noncomputable def fragment2741 : Cut 72057594037928001 1008806316531007420 :=
  .split 14 fragment860 fragment2740

private noncomputable def fragment2742 : Cut 72057594037928001 1008806316530999228 :=
  .split 13 fragment856 fragment2741

private noncomputable def fragment2743 : Cut 72057594037928001 1008806316530995132 :=
  .split 12 fragment842 fragment2742

private noncomputable def fragment2744 : Cut 72057594037928001 1008806316530993084 :=
  .split 11 fragment660 fragment2743

private noncomputable def fragment2745 : Cut 65 0 :=
  .infer (show Rule 65 72057594037928001 1008806316530993084 from
    ⟨0, 6, [⟨0, -1, 1⟩, ⟨1, -1, 1⟩, ⟨-1, 0, 1⟩], rfl, rfl, rfl⟩) fragment2744

private noncomputable def fragment7858 : Cut 2305843009213696001 34299414762054743930 :=
  .split 20 fragment6898 fragment7857

private noncomputable def fragment7859 : Cut 2305843009213696001 34299414762054219642 :=
  .split 19 fragment6383 fragment7858

private noncomputable def fragment7860 : Cut 2305843009213696001 34299414762053957498 :=
  .split 18 fragment6171 fragment7859

private noncomputable def fragment7861 : Cut 2305843009213696001 34299414762053826426 :=
  .split 17 fragment5627 fragment7860

private noncomputable def fragment7862 : Cut 2305843009213696001 34299414762053760890 :=
  .split 16 fragment5588 fragment7861

private noncomputable def fragment7863 : Cut 2305843009213696001 34299414762053728122 :=
  .split 15 fragment5431 fragment7862

private noncomputable def fragment7864 : Cut 2049 64 :=
  .infer (show Rule 2049 2305843009213696001 34299414762053728058 from
    ⟨0, 11, [⟨0, -1, 1⟩, ⟨1, -1, 1⟩, ⟨-1, 0, 1⟩], rfl, rfl, rfl⟩) fragment7863

private noncomputable def fragment11606 : Cut 36893488147419136001 38034303977327090958070 :=
  .split 20 fragment10514 fragment11605

private noncomputable def fragment11607 : Cut 36893488147419136001 38034303977327090433782 :=
  .split 19 fragment9906 fragment11606

private noncomputable def fragment11608 : Cut 36893488147419136001 38034303977327090171638 :=
  .split 18 fragment9755 fragment11607

private noncomputable def fragment11609 : Cut 32769 2240 :=
  .infer (show Rule 32769 36893488147419136001 38034303977327090169398 from
    ⟨0, 15, [⟨0, -1, 1⟩, ⟨1, -1, 1⟩, ⟨-1, 0, 1⟩, ⟨-1, 1, -1⟩], rfl, rfl, rfl⟩) fragment11608

private noncomputable def fragment14273 : Cut 295147905179353088001 303071934689311778856430 :=
  .split 20 fragment13018 fragment14272

private noncomputable def fragment14274 : Cut 262145 39360 :=
  .infer (show Rule 262145 295147905179353088001 303071934689311778817070 from
    ⟨0, 18, [⟨1, -1, 1⟩, ⟨0, -1, 1⟩, ⟨-1, 0, 1⟩, ⟨-1, 1, -1⟩], rfl, rfl, rfl⟩) fragment14273

private noncomputable def fragment16652 : Cut 1180591620717412352001 1208925819649813547170782 :=
  .split 21 fragment15338 fragment16651

private noncomputable def fragment16653 : Cut 1048577 375744 :=
  .infer (show Rule 1048577 1180591620717412352001 78580196721730154437541918 from
    ⟨0, 20, [⟨-1, 0, 1⟩, ⟨-1, 1, -1⟩, ⟨0, -1, 1⟩, ⟨1, -1, 1⟩], rfl, rfl, rfl⟩) fragment16652

private noncomputable def fragment17923 : Cut 1 1048574 :=
  .split 20 fragment16653 fragment17922

private noncomputable def fragment17924 : Cut 1 524286 :=
  .split 19 fragment15016 fragment17923

private noncomputable def fragment17925 : Cut 1 262142 :=
  .split 18 fragment14274 fragment17924

private noncomputable def fragment17926 : Cut 1 131070 :=
  .split 17 fragment12610 fragment17925

private noncomputable def fragment17927 : Cut 1 65534 :=
  .split 16 fragment12373 fragment17926

private noncomputable def fragment17928 : Cut 1 32766 :=
  .split 15 fragment11609 fragment17927

private noncomputable def fragment17929 : Cut 1 16382 :=
  .split 14 fragment9348 fragment17928

private noncomputable def fragment17930 : Cut 1 8190 :=
  .split 13 fragment9298 fragment17929

private noncomputable def fragment17931 : Cut 1 4094 :=
  .split 12 fragment9046 fragment17930

private noncomputable def fragment17932 : Cut 1 2046 :=
  .split 11 fragment7864 fragment17931

private noncomputable def fragment17933 : Cut 1 1022 :=
  .split 10 fragment4781 fragment17932

private noncomputable def fragment17934 : Cut 1 510 :=
  .split 9 fragment4774 fragment17933

private noncomputable def fragment17935 : Cut 1 254 :=
  .split 8 fragment4691 fragment17934

private noncomputable def fragment17936 : Cut 1 126 :=
  .split 7 fragment4164 fragment17935

private noncomputable def fragment17937 : Cut 1 62 :=
  .split 6 fragment2745 fragment17936

private noncomputable def fragment17938 : Cut 1 0 :=
  .infer (show Rule 1 1 62 from
    ⟨0, 0, [⟨-3, 1, 2⟩], rfl, rfl, rfl⟩) fragment17937

private noncomputable def fragment20319 : Cut 2305843009213694082 34299414762055825273 :=
  .split 15 fragment18968 fragment20318

private noncomputable def fragment20320 : Cut 2305843009213694082 34299414762055808889 :=
  .split 14 fragment18617 fragment20319

private noncomputable def fragment20321 : Cut 2305843009213694082 34299414762055800697 :=
  .split 13 fragment18585 fragment20320

private noncomputable def fragment20322 : Cut 2305843009213694082 34299414762055796601 :=
  .split 12 fragment18436 fragment20321

private noncomputable def fragment20323 : Cut 130 0 :=
  .infer (show Rule 130 2305843009213694082 34299414762055796601 from
    ⟨1, 7, [⟨0, -1, 1⟩, ⟨1, -1, 1⟩, ⟨1, 0, -1⟩], rfl, rfl, rfl⟩) fragment20322

private noncomputable def fragment23180 :
    Cut 2361183241434822608898 14855294674120463362530768889 :=
  .split 15 fragment21860 fragment23179

private noncomputable def fragment23181 : Cut 2050 0 :=
  .infer (show Rule 2050 2361183241434822608898 14855294674120463362530768889 from
    ⟨1, 11, [⟨1, -1, 1⟩, ⟨0, -1, 1⟩, ⟨1, 0, -1⟩, ⟨0, 1, -1⟩], rfl, rfl, rfl⟩) fragment23180

private noncomputable def fragment32469 : Cut 2 100663293 :=
  .split 27 fragment31381 fragment32468

private noncomputable def fragment32470 : Cut 2 33554429 :=
  .split 26 fragment30975 fragment32469

private noncomputable def fragment32471 : Cut 2 16777213 :=
  .split 24 fragment30564 fragment32470

private noncomputable def fragment32472 : Cut 2 8388605 :=
  .split 23 fragment30528 fragment32471

private noncomputable def fragment32473 : Cut 2 4194301 :=
  .split 22 fragment30387 fragment32472

private noncomputable def fragment32474 : Cut 2 3145725 :=
  .split 20 fragment29966 fragment32473

private noncomputable def fragment32475 : Cut 2 2621437 :=
  .split 19 fragment29001 fragment32474

private noncomputable def fragment32476 : Cut 2 2359293 :=
  .split 18 fragment28140 fragment32475

private noncomputable def fragment32477 : Cut 2 2228221 :=
  .split 17 fragment27367 fragment32476

private noncomputable def fragment32478 : Cut 2 2162685 :=
  .split 16 fragment26899 fragment32477

private noncomputable def fragment32479 : Cut 2 2129917 :=
  .split 15 fragment26141 fragment32478

private noncomputable def fragment32480 : Cut 2 2113533 :=
  .split 14 fragment25213 fragment32479

private noncomputable def fragment32481 : Cut 2 2105341 :=
  .split 13 fragment25027 fragment32480

private noncomputable def fragment32482 : Cut 2 2101245 :=
  .split 12 fragment24497 fragment32481

private noncomputable def fragment32483 : Cut 2 2099197 :=
  .split 11 fragment23181 fragment32482

private noncomputable def fragment32484 : Cut 2 2098173 :=
  .split 10 fragment21671 fragment32483

private noncomputable def fragment32485 : Cut 2 2097661 :=
  .split 9 fragment21643 fragment32484

private noncomputable def fragment32486 : Cut 2 2097405 :=
  .split 8 fragment21325 fragment32485

private noncomputable def fragment32487 : Cut 2 2097277 :=
  .split 7 fragment20323 fragment32486

private noncomputable def fragment32488 : Cut 2 0 :=
  .infer (show Rule 2 2 2097277 from
    ⟨1, 1, [⟨-3, 1, 2⟩, ⟨-2, 3, -1⟩], rfl, rfl, rfl⟩) fragment32487

private noncomputable def fragment42316 : Cut 4 68937580539 :=
  .split 30 fragment40947 fragment42315

private noncomputable def fragment42317 : Cut 4 68803362811 :=
  .split 27 fragment40655 fragment42316

private noncomputable def fragment42318 : Cut 4 68794974203 :=
  .split 23 fragment40344 fragment42317

private noncomputable def fragment42319 : Cut 4 68793925627 :=
  .split 20 fragment40033 fragment42318

private noncomputable def fragment42320 : Cut 4 68793401339 :=
  .split 19 fragment39536 fragment42319

private noncomputable def fragment42321 : Cut 4 68793139195 :=
  .split 18 fragment38929 fragment42320

private noncomputable def fragment42322 : Cut 4 68793008123 :=
  .split 17 fragment38554 fragment42321

private noncomputable def fragment42323 : Cut 4 68792942587 :=
  .split 16 fragment38002 fragment42322

private noncomputable def fragment42324 : Cut 4 68792909819 :=
  .split 15 fragment37256 fragment42323

private noncomputable def fragment42325 : Cut 4 68792893435 :=
  .split 14 fragment36651 fragment42324

private noncomputable def fragment42326 : Cut 4 68792885243 :=
  .split 13 fragment36359 fragment42325

private noncomputable def fragment42327 : Cut 4 68792881147 :=
  .split 12 fragment35693 fragment42326

private noncomputable def fragment42328 : Cut 4 68792880123 :=
  .split 10 fragment34678 fragment42327

private noncomputable def fragment42329 : Cut 4 68792879611 :=
  .split 9 fragment34575 fragment42328

private noncomputable def fragment42330 : Cut 4 68792879355 :=
  .split 8 fragment34071 fragment42329

private noncomputable def fragment42331 : Cut 4 0 :=
  .infer (show Rule 4 4 68792879355 from
    ⟨2, 2, [⟨-2, 3, -1⟩, ⟨-3, 1, 2⟩], rfl, rfl, rfl⟩) fragment42330

private noncomputable def fragment48151 : Cut 8 1306961870839 :=
  .split 56 fragment46813 fragment48150

private noncomputable def fragment48152 : Cut 8 1306960822263 :=
  .split 20 fragment46425 fragment48151

private noncomputable def fragment48153 : Cut 8 1306960297975 :=
  .split 19 fragment46139 fragment48152

private noncomputable def fragment48154 : Cut 8 1306960035831 :=
  .split 18 fragment45603 fragment48153

private noncomputable def fragment48155 : Cut 8 1306959904759 :=
  .split 17 fragment45308 fragment48154

private noncomputable def fragment48156 : Cut 8 1306959839223 :=
  .split 16 fragment44921 fragment48155

private noncomputable def fragment48157 : Cut 8 1306959822839 :=
  .split 14 fragment44450 fragment48156

private noncomputable def fragment48158 : Cut 8 1306959814647 :=
  .split 13 fragment44112 fragment48157

private noncomputable def fragment48159 : Cut 8 1306959813623 :=
  .split 10 fragment43536 fragment48158

private noncomputable def fragment48160 : Cut 8 1306959813111 :=
  .split 9 fragment43283 fragment48159

private noncomputable def fragment48161 : Cut 8 0 :=
  .infer (show Rule 8 8 1306959813111 from
    ⟨3, 3, [⟨-2, 3, -1⟩, ⟨-3, 1, 2⟩], rfl, rfl, rfl⟩) fragment48160

private noncomputable def fragment50225 : Cut 16 81031896047 :=
  .split 10 fragment48500 fragment50224

private noncomputable def fragment50226 : Cut 16 0 :=
  .infer (show Rule 16 16 81031896047 from
    ⟨4, 4, [⟨-2, 3, -1⟩, ⟨-3, 1, 2⟩], rfl, rfl, rfl⟩) fragment50225

private noncomputable def fragment54177 :
    Cut 2475880078570760549798250560 14855280471424563298862888889 :=
  .split 23 fragment53046 fragment54176

private noncomputable def fragment54178 :
    Cut 2475880078570760549798250560 14855280471424563298858694585 :=
  .split 22 fragment50799 fragment54177

private noncomputable def fragment54179 :
    Cut 2475880078570760549798250560 14855280471424563298857646009 :=
  .split 20 fragment52885 fragment54178

private noncomputable def fragment54180 :
    Cut 2475880078570760549798250560 14855280471424563298857121721 :=
  .split 19 fragment52499 fragment54179

private noncomputable def fragment54181 :
    Cut 2475880078570760549798250560 14855280471424563298856859577 :=
  .split 18 fragment52348 fragment54180

private noncomputable def fragment54182 :
    Cut 2475880078570760549798250560 14855280471424563298856728505 :=
  .split 17 fragment51944 fragment54181

private noncomputable def fragment54183 :
    Cut 2475880078570760549798250560 14855280471424563298856662969 :=
  .split 16 fragment51908 fragment54182

private noncomputable def fragment54184 :
    Cut 2475880078570760549798250560 14855280471424563298856630201 :=
  .split 15 fragment51750 fragment54183

private noncomputable def fragment54185 : Cut 2112 1 :=
  .infer (show Rule 2112 2475880078570760549798250560 14855280471424563298856630200 from
    ⟨6, 11, [⟨0, -1, 1⟩, ⟨1, -1, 1⟩, ⟨-1, 0, 1⟩, ⟨0, 1, -1⟩], rfl, rfl, rfl⟩) fragment54184

private noncomputable def fragment57953 :
    Cut 39614081257132168796772008000 89131682828547379793811697589 :=
  .split 20 fragment56859 fragment57952

private noncomputable def fragment57954 :
    Cut 39614081257132168796772008000 89131682828547379793811173301 :=
  .split 19 fragment56544 fragment57953

private noncomputable def fragment57955 :
    Cut 39614081257132168796772008000 89131682828547379793810911157 :=
  .split 18 fragment56432 fragment57954

private noncomputable def fragment57956 : Cut 32832 2049 :=
  .infer (show Rule 32832 39614081257132168796772008000 267395048485642139379284797364 from
    ⟨6, 15, [⟨0, -1, 1⟩, ⟨1, -1, 1⟩, ⟨-1, 0, 1⟩, ⟨0, 1, -1⟩], rfl, rfl, rfl⟩) fragment57955

private noncomputable def fragment60356 :
    Cut 316912650057057350374176063552 20995463066280049462297737551789 :=
  .split 20 fragment59195 fragment60355

private noncomputable def fragment60357 : Cut 262208 38913 :=
  .infer (show Rule 262208 316912650057057350374176063552 21153938734121691971551620712364 from
    ⟨6, 18, [⟨-1, 0, 1⟩, ⟨0, -1, 1⟩, ⟨1, -1, 1⟩, ⟨-1, 1, -1⟩, ⟨0, 1, -1⟩],
      rfl, rfl, rfl⟩) fragment60356

private noncomputable def fragment64424 : Cut 64 31457213 :=
  .split 26 fragment63048 fragment64423

private noncomputable def fragment64425 : Cut 64 14679997 :=
  .split 24 fragment62741 fragment64424

private noncomputable def fragment64426 : Cut 64 6291389 :=
  .split 23 fragment62734 fragment64425

private noncomputable def fragment64427 : Cut 64 2097085 :=
  .split 22 fragment62612 fragment64426

private noncomputable def fragment64428 : Cut 64 1048509 :=
  .split 20 fragment62163 fragment64427

private noncomputable def fragment64429 : Cut 64 524221 :=
  .split 19 fragment60954 fragment64428

private noncomputable def fragment64430 : Cut 64 262077 :=
  .split 18 fragment60357 fragment64429

private noncomputable def fragment64431 : Cut 64 131005 :=
  .split 17 fragment58774 fragment64430

private noncomputable def fragment64432 : Cut 64 65469 :=
  .split 16 fragment58560 fragment64431

private noncomputable def fragment64433 : Cut 64 32701 :=
  .split 15 fragment57956 fragment64432

private noncomputable def fragment64434 : Cut 64 16317 :=
  .split 14 fragment55969 fragment64433

private noncomputable def fragment64435 : Cut 64 8125 :=
  .split 13 fragment55920 fragment64434

private noncomputable def fragment64436 : Cut 64 4029 :=
  .split 12 fragment55616 fragment64435

private noncomputable def fragment64437 : Cut 64 1981 :=
  .split 11 fragment54185 fragment64436

private noncomputable def fragment64438 : Cut 64 1 :=
  .infer (show Rule 64 64 1980 from
    ⟨6, 6, [⟨-3, 1, 2⟩], rfl, rfl, rfl⟩) fragment64437

private noncomputable def fragment66351 :
    Cut 39614081257132168796771979392 247588007857076055049821581171 :=
  .split 17 fragment64955 fragment66350

private noncomputable def fragment66352 :
    Cut 39614081257132168796771979392 247588007857076055049821515635 :=
  .split 16 fragment64816 fragment66351

private noncomputable def fragment66353 : Cut 4224 3 :=
  .infer (show Rule 4224 39614081257132168796771979392 247588007857076055049821515632 from
    ⟨7, 12, [⟨0, -1, 1⟩, ⟨1, 0, -1⟩, ⟨1, -1, 1⟩, ⟨0, 1, -1⟩], rfl, rfl, rfl⟩) fragment66352

private noncomputable def fragment73937 : Cut 128 68815945595 :=
  .split 27 fragment72666 fragment73936

private noncomputable def fragment73938 : Cut 128 68799168379 :=
  .split 24 fragment72382 fragment73937

private noncomputable def fragment73939 : Cut 128 68790779771 :=
  .split 23 fragment72345 fragment73938

private noncomputable def fragment73940 : Cut 128 68789731195 :=
  .split 20 fragment72120 fragment73939

private noncomputable def fragment73941 : Cut 128 68789206907 :=
  .split 19 fragment71347 fragment73940

private noncomputable def fragment73942 : Cut 128 68788944763 :=
  .split 18 fragment70617 fragment73941

private noncomputable def fragment73943 : Cut 128 68788813691 :=
  .split 17 fragment69861 fragment73942

private noncomputable def fragment73944 : Cut 128 68788748155 :=
  .split 16 fragment69343 fragment73943

private noncomputable def fragment73945 : Cut 128 68788715387 :=
  .split 15 fragment68385 fragment73944

private noncomputable def fragment73946 : Cut 128 68788699003 :=
  .split 14 fragment67105 fragment73945

private noncomputable def fragment73947 : Cut 128 68788690811 :=
  .split 13 fragment66933 fragment73946

private noncomputable def fragment73948 : Cut 128 68788686715 :=
  .split 12 fragment66353 fragment73947

private noncomputable def fragment73949 : Cut 128 3 :=
  .infer (show Rule 128 128 68788686712 from
    ⟨7, 7, [⟨-3, 1, 2⟩, ⟨-2, 3, -1⟩], rfl, rfl, rfl⟩) fragment73948

private noncomputable def fragment80243 : Cut 256 71675697692407 :=
  .split 56 fragment79069 fragment80242

private noncomputable def fragment80244 : Cut 256 71675696643831 :=
  .split 20 fragment78667 fragment80243

private noncomputable def fragment80245 : Cut 256 71675696119543 :=
  .split 19 fragment78019 fragment80244

private noncomputable def fragment80246 : Cut 256 71675695857399 :=
  .split 18 fragment77211 fragment80245

private noncomputable def fragment80247 : Cut 256 71675695726327 :=
  .split 17 fragment76594 fragment80246

private noncomputable def fragment80248 : Cut 256 71675695660791 :=
  .split 16 fragment76098 fragment80247

private noncomputable def fragment80249 : Cut 256 71675695644407 :=
  .split 14 fragment75377 fragment80248

private noncomputable def fragment80250 : Cut 256 71675695636215 :=
  .split 13 fragment74988 fragment80249

private noncomputable def fragment80251 : Cut 256 7 :=
  .infer (show Rule 256 256 71675695636208 from
    ⟨8, 8, [⟨-2, 3, -1⟩, ⟨-3, 1, 2⟩], rfl, rfl, rfl⟩) fragment80250

private noncomputable def fragment82956 : Cut 512 1306959994351 :=
  .split 19 fragment81545 fragment82955

private noncomputable def fragment82957 : Cut 512 1306959863279 :=
  .split 17 fragment81179 fragment82956

private noncomputable def fragment82958 : Cut 512 1306959846895 :=
  .split 14 fragment80773 fragment82957

private noncomputable def fragment82959 : Cut 512 15 :=
  .infer (show Rule 512 512 1306959846880 from
    ⟨9, 9, [⟨-2, 3, -1⟩, ⟨-3, 1, 2⟩], rfl, rfl, rfl⟩) fragment82958

private noncomputable def fragment86794 :
    Cut 2596148429267413814265248164644864 5192296858534827628531596985858035 :=
  .split 22 fragment85719 fragment86793

private noncomputable def fragment86795 :
    Cut 2596148429267413814265248164644864 5192296858534827628531596983760883 :=
  .split 21 fragment85242 fragment86794

private noncomputable def fragment86796 :
    Cut 2596148429267413814265248164644864 5192296858534827628531596982712307 :=
  .split 20 fragment84989 fragment86795

private noncomputable def fragment86797 :
    Cut 2596148429267413814265248164644864 5192296858534827628531596982188019 :=
  .split 19 fragment84476 fragment86796

private noncomputable def fragment86798 :
    Cut 2596148429267413814265248164644864 5192296858534827628531596981925875 :=
  .split 18 fragment84279 fragment86797

private noncomputable def fragment86799 : Cut 34816 67 :=
  .infer (show Rule 34816 2596148429267413814265248164644864 5192296858534827628531596981925808 from
    ⟨11, 15, [⟨0, -1, 1⟩, ⟨-1, 0, 1⟩, ⟨0, 1, -1⟩, ⟨1, -1, 1⟩, ⟨1, 0, -1⟩],
      rfl, rfl, rfl⟩) fragment86798

private noncomputable def fragment89845 : Cut 20769187434139310514121985317144576 8804750776299 :=
  .split 20 fragment88556 fragment89844

private noncomputable def fragment89846 : Cut 264192 32835 :=
  .infer (show Rule 264192 20769187434139310514121985317144576 8804750743464 from
    ⟨11, 18, [⟨-1, 0, 1⟩, ⟨0, -1, 1⟩, ⟨0, 1, -1⟩, ⟨-1, 1, -1⟩, ⟨1, 0, -1⟩],
      rfl, rfl, rfl⟩) fragment89845

private noncomputable def fragment92193 : Cut 83076749736557242056487941268572160 34427220955 :=
  .split 21 fragment90851 fragment92192

private noncomputable def fragment92194 : Cut 1050624 360515 :=
  .infer (show Rule 1050624 83076749736557242056487941268572160 34426861464 from
    ⟨11, 20, [⟨-1, 0, 1⟩, ⟨0, 1, -1⟩, ⟨-1, 1, -1⟩, ⟨1, 0, -1⟩], rfl, rfl, rfl⟩) fragment92193

private noncomputable def fragment95326 : Cut 2048 83884027 :=
  .split 24 fragment93829 fragment95325

private noncomputable def fragment95327 : Cut 2048 75495419 :=
  .split 23 fragment93758 fragment95326

private noncomputable def fragment95328 : Cut 2048 71301115 :=
  .split 22 fragment93526 fragment95327

private noncomputable def fragment95329 : Cut 2048 69203963 :=
  .split 21 fragment92648 fragment95328

private noncomputable def fragment95330 : Cut 2048 68155387 :=
  .split 20 fragment92194 fragment95329

private noncomputable def fragment95331 : Cut 2048 67631099 :=
  .split 19 fragment90641 fragment95330

private noncomputable def fragment95332 : Cut 2048 67368955 :=
  .split 18 fragment89846 fragment95331

private noncomputable def fragment95333 : Cut 2048 67237883 :=
  .split 17 fragment88096 fragment95332

private noncomputable def fragment95334 : Cut 2048 67172347 :=
  .split 16 fragment87818 fragment95333

private noncomputable def fragment95335 : Cut 2048 67139579 :=
  .split 15 fragment86799 fragment95334

private noncomputable def fragment95336 : Cut 2048 67 :=
  .infer (show Rule 2048 2048 67139512 from
    ⟨11, 11, [⟨-3, 1, 2⟩, ⟨-2, 3, -1⟩], rfl, rfl, rfl⟩) fragment95335

private noncomputable def fragment102123 : Cut 4096 71538258735095 :=
  .split 23 fragment100918 fragment102122

private noncomputable def fragment102124 : Cut 4096 71538254540791 :=
  .split 22 fragment100363 fragment102123

private noncomputable def fragment102125 : Cut 4096 71538252443639 :=
  .split 21 fragment100150 fragment102124

private noncomputable def fragment102126 : Cut 4096 71538251395063 :=
  .split 20 fragment99891 fragment102125

private noncomputable def fragment102127 : Cut 4096 71538250870775 :=
  .split 19 fragment98981 fragment102126

private noncomputable def fragment102128 : Cut 4096 71538250608631 :=
  .split 18 fragment98137 fragment102127

private noncomputable def fragment102129 : Cut 4096 71538250477559 :=
  .split 17 fragment96912 fragment102128

private noncomputable def fragment102130 : Cut 4096 71538250412023 :=
  .split 16 fragment96519 fragment102129

private noncomputable def fragment102131 : Cut 4096 199 :=
  .infer (show Rule 4096 4096 71538250411824 from
    ⟨12, 12, [⟨-2, 3, -1⟩, ⟨-3, 1, 2⟩], rfl, rfl, rfl⟩) fragment102130

private noncomputable def fragment105375 : Cut 8192 81001111535 :=
  .split 20 fragment104084 fragment105374

private noncomputable def fragment105376 : Cut 8192 81000587247 :=
  .split 19 fragment103411 fragment105375

private noncomputable def fragment105377 : Cut 8192 81000456175 :=
  .split 17 fragment102762 fragment105376

private noncomputable def fragment105378 : Cut 8192 463 :=
  .infer (show Rule 8192 8192 81000455712 from
    ⟨13, 13, [⟨-2, 3, -1⟩, ⟨-3, 1, 2⟩], rfl, rfl, rfl⟩) fragment105377

private noncomputable def fragment108677 :
    Cut 2658455991569831745807614120560984064 5316911983139663491615237046879801319 :=
  .split 21 fragment107338 fragment108676

private noncomputable def fragment108678 :
    Cut 2658455991569831745807614120560984064 5316911983139663491615237046878752743 :=
  .split 20 fragment107093 fragment108677

private noncomputable def fragment108679 : Cut 294912 2247 :=
  .infer (show
      Rule 294912 2658455991569831745807614120560984064 5316911983139663491615238146390390560 from
    ⟨15, 18, [⟨-1, 0, 1⟩, ⟨0, 1, -1⟩, ⟨1, -1, 1⟩, ⟨1, 0, -1⟩, ⟨0, -1, 1⟩],
      rfl, rfl, rfl⟩) fragment108678

private noncomputable def fragment114024 : Cut 32768 1100669222903 :=
  .split 27 fragment113264 fragment114023

private noncomputable def fragment114025 : Cut 32768 1100602114039 :=
  .split 26 fragment112362 fragment114024

private noncomputable def fragment114026 : Cut 32768 1100593725431 :=
  .split 23 fragment112034 fragment114025

private noncomputable def fragment114027 : Cut 32768 1100589531127 :=
  .split 22 fragment111704 fragment114026

private noncomputable def fragment114028 : Cut 32768 1100587433975 :=
  .split 21 fragment111415 fragment114027

private noncomputable def fragment114029 : Cut 32768 1100586385399 :=
  .split 20 fragment110904 fragment114028

private noncomputable def fragment114030 : Cut 32768 1100585861111 :=
  .split 19 fragment109558 fragment114029

private noncomputable def fragment114031 : Cut 32768 1100585598967 :=
  .split 18 fragment108679 fragment114030

private noncomputable def fragment114032 : Cut 32768 2247 :=
  .infer (show Rule 32768 32768 1100585596720 from
    ⟨15, 15, [⟨-3, 1, 2⟩, ⟨-2, 3, -1⟩], rfl, rfl, rfl⟩) fragment114031

private noncomputable def fragment118223 : Cut 65536 11819212783 :=
  .split 23 fragment116869 fragment118222

private noncomputable def fragment118224 : Cut 65536 11815018479 :=
  .split 22 fragment116638 fragment118223

private noncomputable def fragment118225 : Cut 65536 11812921327 :=
  .split 21 fragment116365 fragment118224

private noncomputable def fragment118226 : Cut 65536 11811872751 :=
  .split 20 fragment116193 fragment118225

private noncomputable def fragment118227 : Cut 65536 11811348463 :=
  .split 19 fragment115011 fragment118226

private noncomputable def fragment118228 : Cut 65536 6607 :=
  .infer (show Rule 65536 65536 11811341856 from
    ⟨16, 16, [⟨-3, 1, 2⟩, ⟨-2, 3, -1⟩], rfl, rfl, rfl⟩) fragment118227

private noncomputable def fragment120224 : Cut 131072 11813632991 :=
  .split 22 fragment118702 fragment120223

private noncomputable def fragment120225 : Cut 131072 11811535839 :=
  .split 21 fragment118379 fragment120224

private noncomputable def fragment120226 : Cut 131072 15327 :=
  .infer (show Rule 131072 131072 11811520512 from
    ⟨17, 17, [⟨-2, 3, -1⟩], rfl, rfl, rfl⟩) fragment120225

private noncomputable def fragment122194 :
    Cut 42535295865117307932921825928972337152 35227323898831 :=
  .split 22 fragment120810 fragment122193

private noncomputable def fragment122195 :
    Cut 42535295865117307932921825928972337152 35227321801679 :=
  .split 21 fragment120553 fragment122194

private noncomputable def fragment122196 : Cut 1310720 39375 :=
  .infer (show Rule 1310720 42535295865117307932921825928972337152 44023414858240 from
    ⟨18, 20, [⟨-1, 0, 1⟩, ⟨0, 1, -1⟩, ⟨1, 0, -1⟩, ⟨-1, 1, -1⟩], rfl, rfl, rfl⟩) fragment122195

private noncomputable def fragment125323 : Cut 262144 8690261999 :=
  .split 27 fragment124027 fragment125322

private noncomputable def fragment125324 : Cut 262144 8623153135 :=
  .split 26 fragment123755 fragment125323

private noncomputable def fragment125325 : Cut 262144 8606375919 :=
  .split 24 fragment123417 fragment125324

private noncomputable def fragment125326 : Cut 262144 8597987311 :=
  .split 23 fragment123362 fragment125325

private noncomputable def fragment125327 : Cut 262144 8593793007 :=
  .split 22 fragment123120 fragment125326

private noncomputable def fragment125328 : Cut 262144 8591695855 :=
  .split 21 fragment122693 fragment125327

private noncomputable def fragment125329 : Cut 262144 8590647279 :=
  .split 20 fragment122196 fragment125328

private noncomputable def fragment125330 : Cut 262144 39375 :=
  .infer (show Rule 262144 262144 8590607904 from
    ⟨18, 18, [⟨-3, 1, 2⟩, ⟨-2, 3, -1⟩], rfl, rfl, rfl⟩) fragment125329

private noncomputable def fragment128432 : Cut 524288 8621767647 :=
  .split 26 fragment126867 fragment128431

private noncomputable def fragment128433 : Cut 524288 8604990431 :=
  .split 24 fragment126555 fragment128432

private noncomputable def fragment128434 : Cut 524288 8596601823 :=
  .split 23 fragment126405 fragment128433

private noncomputable def fragment128435 : Cut 524288 8592407519 :=
  .split 22 fragment126108 fragment128434

private noncomputable def fragment128436 : Cut 524288 8590310367 :=
  .split 21 fragment125707 fragment128435

private noncomputable def fragment128437 : Cut 524288 113631 :=
  .infer (show Rule 524288 524288 8590196736 from
    ⟨19, 19, [⟨-2, 3, -1⟩], rfl, rfl, rfl⟩) fragment128436

private noncomputable def fragment132645 : Cut 1048576 501595103 :=
  .split 30 fragment131366 fragment132644

private noncomputable def fragment132646 : Cut 1048576 233159647 :=
  .split 28 fragment131041 fragment132645

private noncomputable def fragment132647 : Cut 1048576 98941919 :=
  .split 27 fragment130818 fragment132646

private noncomputable def fragment132648 : Cut 1048576 31833055 :=
  .split 26 fragment130544 fragment132647

private noncomputable def fragment132649 : Cut 1048576 15055839 :=
  .split 24 fragment130070 fragment132648

private noncomputable def fragment132650 : Cut 1048576 6667231 :=
  .split 23 fragment129857 fragment132649

private noncomputable def fragment132651 : Cut 1048576 2472927 :=
  .split 22 fragment129565 fragment132650

private noncomputable def fragment132652 : Cut 1048576 375775 :=
  .split 21 fragment129089 fragment132651

private noncomputable def fragment136905 : Cut 0 100663295 :=
  .split 27 fragment135142 fragment136904

private noncomputable def fragment136906 : Cut 0 33554431 :=
  .split 26 fragment134803 fragment136905

private noncomputable def fragment136907 : Cut 0 16777215 :=
  .split 24 fragment134209 fragment136906

private noncomputable def fragment136908 : Cut 0 8388607 :=
  .split 23 fragment134066 fragment136907

private noncomputable def fragment136909 : Cut 0 4194303 :=
  .split 22 fragment133799 fragment136908

private noncomputable def fragment136910 : Cut 0 2097151 :=
  .split 21 fragment133387 fragment136909

private noncomputable def fragment136911 : Cut 0 1048575 :=
  .split 20 fragment132652 fragment136910

private noncomputable def fragment136912 : Cut 0 524287 :=
  .split 19 fragment128437 fragment136911

private noncomputable def fragment136913 : Cut 0 262143 :=
  .split 18 fragment125330 fragment136912

private noncomputable def fragment136914 : Cut 0 131071 :=
  .split 17 fragment120226 fragment136913

private noncomputable def fragment136915 : Cut 0 65535 :=
  .split 16 fragment118228 fragment136914

private noncomputable def fragment136916 : Cut 0 32767 :=
  .split 15 fragment114032 fragment136915

private noncomputable def fragment136917 : Cut 0 16383 :=
  .split 14 fragment106557 fragment136916

private noncomputable def fragment136918 : Cut 0 8191 :=
  .split 13 fragment105378 fragment136917

private noncomputable def fragment136919 : Cut 0 4095 :=
  .split 12 fragment102131 fragment136918

private noncomputable def fragment136920 : Cut 0 2047 :=
  .split 11 fragment95336 fragment136919

private noncomputable def fragment136921 : Cut 0 1023 :=
  .split 10 fragment83584 fragment136920

private noncomputable def fragment136922 : Cut 0 511 :=
  .split 9 fragment82959 fragment136921

private noncomputable def fragment136923 : Cut 0 255 :=
  .split 8 fragment80251 fragment136922

private noncomputable def fragment136924 : Cut 0 127 :=
  .split 7 fragment73949 fragment136923

private noncomputable def fragment136925 : Cut 0 63 :=
  .split 6 fragment64438 fragment136924

private noncomputable def fragment136926 : Cut 0 31 :=
  .split 5 fragment50796 fragment136925

private noncomputable def fragment136927 : Cut 0 15 :=
  .split 4 fragment50226 fragment136926

private noncomputable def fragment136928 : Cut 0 7 :=
  .split 3 fragment48161 fragment136927

private noncomputable def fragment136929 : Cut 0 3 :=
  .split 2 fragment42331 fragment136928

private noncomputable def fragment136930 : Cut 0 1 :=
  .split 1 fragment32488 fragment136929

private noncomputable def fragment136931 : Cut 0 0 :=
  .split 0 fragment17938 fragment136930

public noncomputable def certificate : Cut 0 0 := fragment136931

end MetaMathlibExt.MSTDCardEight
