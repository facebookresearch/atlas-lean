# Calibrated concentration for a sampled interval

For a personal gravimetric air sample, divide the blank-corrected particulate mass by the positive volume of air sampled. Keep the filter result, the pump's flow calibration and the time record separate: none is a concentration on its own.

**Definition.** Take one personal [observation window](worker-task-window.md), with an inlet and method identified. Let $m$ be the sample filter's post-sampling mass minus its tare, in mg. Let $b$ be the mean post-minus-tare mass of the field blanks, in mg. For a sampled volume $V>0$ in m³, report the method's mass concentration estimate

$$
\widehat C=\frac{m-b}{V}.
$$

**Example: a pump and a filter.** A field blank goes through the handling and weighing steps without drawing the worker's air. It estimates a change due to handling, not a second personal exposure. With constant calibrated flow $q$ and uninterrupted elapsed time $d$, the sampled volume is $qd$. For example, 1.5 L/min for 60 min gives 90 L, or 0.090 m³. A filter gain of 0.20 mg with a mean blank gain of 0.02 mg gives 2.0 mg/m³. Report the method's qualifier if the result is below its reporting range; do not replace a small or negative corrected estimate with a claim that the air contained nothing.

A pre- and post-sampling flow check with representative media documents the pump's behavior at those times. Agreement does not establish what happened during a stoppage. Also check what the average means: an integrated sampler collects more air in periods of higher flow. At constant flow, with representative collection and an appropriate method, the volume-weighted concentration estimates a time mean; with varying flow those weights need not agree.

**Contrast: a direct reader.** A direct-reading instrument has a different calibration. For an indication described by a fitted line $y=a+bx$ with nonzero slope in the calibrated range, use [inverse prediction from a fitted line](../../../Chemistry/analytical-chemistry/analytical-calibration-and-inverse-prediction/inverse-prediction.md). The fitted intercept is not the gravimetric field blank. Neither a conversion nor a calibration supplies missing observation time.

## Depends on

- [A worker, task, instrument and observation window](worker-task-window.md)

## Proof depends on

None.

## Sources

- [NIOSH Manual of Analytical Methods, fourth edition, Method 0500, Issue 2 (1994), Sampling steps 5–6, Quality Control steps 10–11, Measurement step 12 and Calculations step 13](https://www.cdc.gov/niosh/docs/2003-154/pdfs/0500.pdf): volume and blank-corrected particulate concentration. The numerical example uses m³ rather than the method's litres.
- [OpenStax, *Calculus Volume 1*, §5.4, “Net Change Theorem”](https://openstax.org/books/calculus-volume-1/pages/5-4-integration-formulas-and-the-net-change-theorem): accumulated volume from flow and, for ideal collection, accumulated mass from concentration times flow.
- [JCGM 200:2012, §2.39, calibration](https://jcgm.bipm.org/vim/en/2.39.html) and [NIST Dataplot, *Calibration*, Description, steps 1–3](https://www.itl.nist.gov/div898/software/dataplot/refman1/auxillar/calibrat.htm): relation between a reference scale and an indication.
- [OSHA Technical Manual, Section II, chapter 1 (2023), Appendix D.A “Calibration”](https://www.osha.gov/otm/section-2-health-hazards/chapter-1): checks of pump flow and representative media.
