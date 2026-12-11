# Splitting a task and bounding an unobserved hour

Splitting a constant-concentration task does not change a shift mean. Losing a task result is different: its duration stays in the denominator, but its contribution to the numerator is unknown. A stated range for that contribution gives a range for the report.

**Theorem (bounds from one missing interval).** Partition a shift of duration $T>0$ into finitely many consecutive intervals. Let $S$ be the sum of duration times mean concentration over the observed intervals. Let $0<M\le T$ be the duration of the one remaining interval and $0\le L\le U$ two finite concentrations. If that interval has time mean $x$ with $L\le x\le U$, then

$$
\frac{S+ML}{T}\ \le\ \bar c_T=\frac{S+Mx}{T}\ \le\ \frac{S+MU}{T}.
$$

Multiplication by $M$ and division by $T$ preserve order. A pointwise bound throughout the gap suffices for the same mean bound when the concentration is integrable; it is not necessary. The endpoints are sharp if both constant completions are allowed.

## Start with a complete log

In this constructed exercise, one worker wears a personal sampler through an eight-hour shift. Treat the following interval means as exact inputs; measurement uncertainty is a separate question.

| Time | Task | Duration (h) | Concentration (mg/m³) | Concentration × time (mg·h/m³) |
| --- | --- | ---: | ---: | ---: |
| 08:00–10:00 | Setup | 2 | 2 | 4 |
| 10:00–15:00 | Packing | 5 | 4 | 20 |
| 15:00–16:00 | Dispatch | 1 | 3 | 3 |

The total is 27 mg·h/m³ and the shift mean is $27/8=3.375$ mg/m³. Suppose concentration was constant at 4 throughout packing. Split that row at noon: $2\times4+3\times4=20$, and the durations still total five hours. The shift mean is unchanged. Counting rows instead would give 3 before the split and 3.25 after it for the very same shift.

**Example: split a constant task.** For a constant value $c$ and positive subdurations $u,v$ summing to $d$, the identity $uc+vc=dc$ preserves the numerator. The denominator is unchanged because $u+v=d$. If all one knows is a five-hour *mean* of 4, one cannot assign 4 to each subinterval as an observation. For example, two hours at 1 and three at 6 also average to 4 over five hours.

## Now remove the dispatch result

Keep the same timeline but mask the last value. The first seven hours contribute $S=24$ mg·h/m³. The covered-time mean is $24/7$ mg/m³; the observed fraction of the shift is $7/8$. Suppose **independent information** bounds the missing hour's *time mean* between 1 and 5 mg/m³, inclusive. These bounds are stipulated for the exercise; they do not come from the earlier readings or a ventilation prediction. The full-shift range is

$$
\left[\frac{24+1\cdot1}{8},\frac{24+1\cdot5}{8}\right]
=[3.125,3.625]\ \mathrm{mg/m^3}.
$$

Both endpoints can occur: keep the observed log and complete the dispatch hour with constant 1 or constant 5. The masked value 3 would give the original 3.375, but the incomplete record cannot select it. Substituting zero gives 3.0 mg/m³, outside even the assumed range.

**Boundary cases.** If $M=0$, there is no missing-interval mean to define: the missing contribution is zero and both endpoint expressions equal $S/T$. If $M=T$, nothing was observed; $S=0$ and the assumed range is all that can be reported. With a positive gap and only nonnegativity, $S/T$ is a lower bound but there is no finite upper bound: the missing hour could have an arbitrarily large constant value.

**Report:** worker and shift; task, instrument and interval log; 7 of 8 hours observed; covered mean $24/7$ mg/m³; full-shift mean between 3.125 and 3.625 mg/m³ *conditional on the stated gap bounds*. This is a deterministic range, not a confidence interval or a judgment about safety or compliance.

## Depends on

- [A duration-weighted shift concentration report](shift-concentration-report.md)
- [Weighted mean](../../../Biology/statistical-genetics/mendelian-randomization/weighted-mean.md)

## Proof depends on

- [A duration-weighted shift concentration report](shift-concentration-report.md)
- [Weighted mean](../../../Biology/statistical-genetics/mendelian-randomization/weighted-mean.md)

## Sources

- [OpenStax, *Calculus Volume 1*, §5.2, equation (5.14), “Properties of the Definite Integral,” and Theorem 5.2, “Comparison Theorem,” part 3](https://openstax.org/books/calculus-volume-1/pages/5-2-the-definite-integral): splitting an interval preserves its total; the integral across a bounded missing interval lies between its duration times its two bounds.
- [NIST, *Dataplot Reference Manual*, “Weighted Mean,” equation (2-20)](https://www.itl.nist.gov/div898/software/dataplot/refman2/ch2/weigmean.pdf): substitute duration for weight. The two constant completions instantiate the definition, not a statistical model for the missing hour.
