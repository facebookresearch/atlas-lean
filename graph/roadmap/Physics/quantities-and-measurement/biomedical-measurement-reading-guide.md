# Biomedical measurement: what does a sampled trace identify?

A bench signal can pass every sample check and still be the wrong waveform. Follow a measurement from the quantity of interest to a calibrated voltage, then test what the recorded numbers can distinguish. The project uses a synthetic signal, not a recording from a person.

## Course map

This is a suggested reading order, not a prerequisite sequence prescribed by either university. Start with elementary circuits, sine waves, units, and the distinction between a function and its values at finitely many points.

| Stage | Undergraduate curriculum | What to hand in |
| --- | --- | --- |
| 1. Model the measurand | [Georgia Tech BMED](https://catalog.gatech.edu/coursesaz/bmed/): 2110 treats material and energy balances; 4781 connects instrumentation with physiology. | A membrane-circuit diagram distinguishing the voltage of interest from the currents used to predict it. |
| 2. Calibrate and sample | Georgia Tech BMED 3500 treats electronic sensors and instrumentation. [UW–Madison B M E 310](https://guide.wisc.edu/courses/b_m_e/) pairs bioinstrumentation lectures with laboratory measurements. | A transfer curve with units, its working range, and a prediction for a reference input not used to fit it. |
| 3. Test what the record identifies | The [UW–Madison biomedical engineering BS](https://guide.wisc.edu/undergraduate/engineering/biomedical-engineering/biomedical-engineering-bs/) places bioinstrumentation alongside a design sequence. | Two synthetic inputs, their common sample record, and either an off-grid observation that tells them apart or a justified bandwidth limit that rules one out. |

## 1. Model the measurand

In a passive membrane model the driving current splits between a leak resistance and a capacitance. If their values are constant, the branch currents are $(u-u_{\rm rest})/R$ and $C\,du/dt$, respectively. Both are currents; neither is the voltage $u$ one wants to observe. Draw each arrow before writing the balance. [Gerstner et al., *Neuronal Dynamics*, §1.3.1, equations (1.3)–(1.4)](https://neuronaldynamics.epfl.ch/online/Ch1.S3.html) gives the circuit and its signs. Compare the Atlas [branch-current sign convention](../electromagnetism-and-circuits/circuit-theory/modified-nodal-analysis/physical-incidence-mul-vec-apply.md). Conservation explains the balance; it does not establish that a particular membrane acts like this circuit.

## 2. Calibrate the transducer and choose the sampling point

Take a strain gauge as a second example. For dimensionless strain $x$, an idealized transducer gives $V=gx+b$, with $b$ in volts and $g$ in volts per unit strain. With known gain and offset and a nonzero gain, [inverting the calibration](strain-gauge-calibration-and-its-covariance/gauge-strain-gauge-voltage.md) returns $x$. Whether the relation holds across the intended range is a bench question. Compare a held-out reference with the strain inferred from its voltage, not with the voltage itself. See the [NIST/SEMATECH *e-Handbook*, §2.3.6.7.2](https://www.itl.nist.gov/div898/handbook/mpc/section3/mpc3672.htm) for linear correction and independent check standards, and [VIM §2.39](https://jcgm.bipm.org/vim/en/2.39.html) for calibration under specified conditions, including uncertainty.

Draw the chain: transducer, analog conditioning, sampler, stored record. Mark where the bandwidth is limited. A real low-pass filter attenuates out-of-band signals; it is not an ideal brick wall. Compare the Atlas [first-order low-pass gain](../../InformationTheory/signal-processing/first-order-complementary-filter-responses/first-order-low-pass-sq-norm.md) with S. W. Smith, *The Scientist and Engineer's Guide to Digital Signal Processing*, ch. 3, [“Analog Filters for Data Conversion,” Fig. 3-7](https://dspguide.com/ch3/4.htm). Digital filtering of an already identical pair of records cannot tell which input produced it.

## 3. Bench project: two inputs, one record

Use a simulated channel with input in millivolts, unity gain, no clipping, no noise, and an ideal point sample every $T=1/4$ second. The two continuous inputs **at the sampler** are $x(t)=\sin(2\pi t)$ and $z(t)=\sin(10\pi t)$ in millivolts, with time in seconds. One oscillates at 1 Hz and the other at 5 Hz. At $t=n/4$ their phases differ by $2\pi n$, so the samples agree for every integer $n$. Halfway between the first two samples, at $t=1/8$, the inputs are $+\sqrt{2}/2$ and $-\sqrt{2}/2$ mV. This off-grid observation, not a longer record on the same grid, distinguishes them.

What if the frequency is known independently to be below 2 Hz? Of these two candidates, only the 1 Hz tone remains. This prior information is not in the record, and attenuating a 5 Hz component with a real filter does not prove it is absent. For a different signal class, the [band-limited sampling theorem](../../Analysis/harmonic-analysis/fourier-transform/band-limited-functions-and-sampling/nyquist-shannon-sampling-theorem/sampling-theorem-for-square-integrable-band-limited-functions.md) gives a positive result: for a square-integrable spectrum supported on $[-B,B]$ with $B>0$ and $2BT\leq 1$, the entire two-sided grid determines its continuous inverse Fourier transform. See *Foundations of Signal Processing*, §5.4.2, Theorem 5.15. Eight samples are not the entire grid, and perpetual sinusoids are not finite-energy signals.

Reproduce the illustrative trace with standard Python:

```python
from math import isclose, pi, sin, sqrt

def voltage(hz, t):
    return sin(2 * pi * hz * t)  # millivolts

for hz in (1, 5):
    samples = [voltage(hz, n / 4) for n in range(8)]
    assert all(isclose(v, w, abs_tol=1e-12)
               for v, w in zip(samples, [0, 1, 0, -1] * 2))
    print(hz, [round(v) for v in samples], round(voltage(hz, 1/8), 6))
assert isclose(voltage(1, 1/8) - voltage(5, 1/8), sqrt(2))
```

Both rows print `[0, 1, 0, -1, 0, 1, 0, -1]`; the last column prints `0.707107` and `-0.707107`. The four-sample pattern is not the proof of equality on the whole grid: the [sampled-sine identity](../../EarthScience/geophysical-data-and-inversion/aliasing-of-uniformly-sampled-signals/uniform-samples-aliasing-sin.md) applies with frequency shift $1/T=4$ Hz. See Vetterli, Kovačević and Goyal, [*Foundations of Signal Processing*, v1.1, §5.4.2, under “Aliasing,” Examples 5.18–5.19](https://fourierandwavelets.org/FSP_v1.1_2014.pdf). Compare the [sampling-map definition](../../Analysis/harmonic-analysis/fourier-transform/band-limited-functions-and-sampling/nyquist-shannon-sampling-theorem/sample-signal.md); it evaluates a signal, not an interpolant.

The [biomedical observation model](https://github.com/facebookresearch/atlas-lean/blob/d0b9f3e58f2b76ec6d32c9deee2dd9cea692be03/PhyslibExt/BiomedicalInstrumentation/Aliasing.lean#L49-L79) records $a x(nT)+b+e_n$ for nonnegative sample indices. Its `calibrated_sample_equality` preserves equality when the gain, offset **and the noise sequence** are the same on both sides. This is substitution, not an assumption that two experimental noise traces coincide. The module's own noninjectivity witness is zero versus a sine at unit sampling; the two nonzero tones above instead use the sampled-sine identity.

**A different question: can we recover a state?** Suppose a known homogeneous linear model has state $e^{tA}x_0$ and known output matrix $H$. At a fixed finite list of times, noiseless outputs determine $x_0$ exactly when the stacked map $x_0\mapsto(He^{t_j A}x_0)_j$ has zero kernel. Read the [matrix criterion](covariance-propagation-and-lipschitz-error-bound/identifiable-iff-trivial-ker.md) and its [sampled-state specialization](https://github.com/facebookresearch/atlas-lean/blob/d0b9f3e58f2b76ec6d32c9deee2dd9cea692be03/PhyslibExt/BiomedicalInstrumentation/SampledState.lean#L43-L78). The principle is Axler, [*Linear Algebra Done Right*, 4th ed., §3B, 3.15](https://linear.axler.net/LADR4e.pdf). The unknown here is an initial vector in a specified model, not an arbitrary waveform.

## What the bench test validates

For an error budget, let the input voltage be $L$-Lipschitz over the timing window, the timestamp error at most $J$ seconds, and the residual calibration error at most $E$ mV in the same voltage units. Before clipping, the [Lipschitz bound](covariance-propagation-and-lipschitz-error-bound/lipschitz-error-propagation.md) and the triangle inequality give at most $LJ+E$ mV error relative to the intended sample. For a differentiable waveform, a bound on the absolute slope supplies $L$ by [OpenStax, *Calculus Volume 1*, §4.4, Mean Value Theorem](https://openstax.org/books/calculus-volume-1/pages/4-4-the-mean-value-theorem). At 10 mV/s, 2 ms and 0.03 mV, the budget is 0.05 mV. If the ideal output is 2 mV but a 1 mV rail clips it to 1 mV, even exact timing and calibration do not rescue the bound. These are illustrative limits, not measured specifications.

Check timing against an independent clock, flag readings at the rails rather than inverting them, and use held-out low, middle and high reference levels to look for systematic error. To separate [precision (VIM §2.15)](https://jcgm.bipm.org/vim/en/2.15.html) from [bias (§2.18)](https://jcgm.bipm.org/vim/en/2.18.html), repeat a fixed reference: readings of 1.2, 1.2 and 1.2 mV against 1.0 mV have no observed spread but a mean error of +0.2 mV.

The synthetic test verifies the predicted ambiguity of this sampling design. It does not show that a transducer measures a particular physiological quantity accurately, or that a device is suitable for clinical use. [VIM §2.45](https://jcgm.bipm.org/vim/en/2.45.html) makes the intended use part of validation. State what independent reference and operating conditions would be needed before interpreting a physical trace.
