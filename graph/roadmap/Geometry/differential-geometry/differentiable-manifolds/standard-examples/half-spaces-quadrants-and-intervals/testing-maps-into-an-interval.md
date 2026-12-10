# Testing smoothness of maps into a closed interval

Let $a<b$ be real numbers, put $J=[a,b]$ with its usual half-line charts, and write $i:J\to\mathbb R$ for the inclusion. Let $M$ be a topological space charted on a topological space $H$, with a model with corners from $H$ into a real normed vector space $E$.

For any $f:M\to J$ and any $r\in\mathbb N\cup\{\infty,\omega\}$, the map $f$ is $C^r$ into the manifold with boundary $J$ if and only if $f$ is continuous and $i\circ f$ is $C^r$ as a real-valued map on $M$. Here $\omega$ denotes the analytic order.

Source: Mathlib, [the criterion using interval inclusion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Instances/Icc.lean#L132 "contMDiff_iff_comp_subtypeVal_Icc").
