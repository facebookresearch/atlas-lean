# A symmetric integral of a characteristic function is a sinc average

Let $μ$ be a finite measure on the real line and $r>0$. Integrating its characteristic function $t↦\int e^{itx}\,dμ(x)$ from $-r$ to $r$ gives $2r\int \operatorname{sinc}(rx)\,dμ(x)$, regarded as a complex number. Here $i^2=-1$, and $\operatorname{sinc}(u)=\sin(u)/u$ for nonzero $u$ with value one at zero.

Source: Mathlib, [`MeasureTheory.integral_charFun_Icc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/IntegralCharFun.lean#L45 "MeasureTheory.integral_charFun_Icc").
