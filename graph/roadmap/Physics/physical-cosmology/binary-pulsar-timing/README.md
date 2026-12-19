# Binary pulsar timing

The orbital decay of binary pulsars by gravitational radiation: the Peters–Mathews energy and angular-momentum losses of an eccentric binary, the resulting evolution of its orbit and period, and the orbital-period-derivative test of PSR B1913+16.

- [Gravitational radiation from an eccentric Keplerian binary](eccentric-binary-gravitational-radiation.md)
- [Orbital decay of an eccentric binary by gravitational radiation](orbital-decay-of-an-eccentric-binary.md)

## Timing predictions

- [Solar time unit in binary pulsar timing](solar-time-in-pulsar-timing.md)
- [Relativistic advance of periastron in an eccentric binary](binary-periastron-advance.md)
- [Einstein delay amplitude in binary pulsar timing](binary-einstein-delay.md)
- [Determining both component masses from two timing parameters](component-masses-from-two-timing-parameters.md)
- [Quadrupole period derivative in solar mass units](solar-unit-quadrupole-prediction.md)
- [Chirp mass form of the eccentric period derivative](chirp-mass-form-of-the-decay-rate.md)
- [Dimensionless timing parameters for eliminating the masses](dimensionless-pulsar-timing-parameters.md)
- [Quadrupole prediction without the component masses](quadrupole-prediction-from-timing-observables.md)

## Kinematic corrections and the comparison

- [Radial motion of a binary relative to the Solar System](binary-barycenter-line-of-sight.md)
- [First-order Doppler factor of an orbital period](first-order-orbital-doppler-factor.md)
- [Line-of-sight contribution from Galactic acceleration](galactic-acceleration-contribution.md)
- [Galactic rotation term for a height-independent rotation curve](galactic-plane-period-correction.md)
- [Vertical acceleration toward the Galactic plane](vertical-galactic-period-correction.md)
- [Derivative of a pointwise reciprocal](derivative-of-a-pointwise-reciprocal.md)
- [Shklovskii contribution to the orbital period derivative](shklovskii-orbital-period-term.md)
- [Proper motion and distance in the Shklovskii correction](proper-motion-in-milliarcseconds.md)
- [Combined kinematic correction to the period derivative](binary-kinematic-period-correction.md)
- [Intrinsic orbital period derivative after kinematic subtraction](intrinsic-binary-period-derivative.md)
- [Orbital decay ratio for a binary pulsar](binary-pulsar-orbital-decay-ratio.md)

## PSR B1913+16: an observational comparison

[Hulse and Taylor](https://articles.adsabs.harvard.edu/pdf/1975ApJ...195L..51H) (1975, p. L51) inferred a binary orbit from the changing pulse period. [Taylor and Weisberg](https://articles.adsabs.harvard.edu/pdf/1982ApJ...253..908T) (1982, abstract and §IV, p. 914) used two relativistic timing parameters to infer the masses and predict the decay independently of the measured period derivative. This is a test of radiation reaction from the orbit, not a measurement of the wave strain at Earth.

[Weisberg and Huang](https://arxiv.org/pdf/1606.02744v1) (2016, abstract, Tables 1–2 and §§4.1, 4.3, 5.1) report a [decay ratio](binary-pulsar-orbital-decay-ratio.md) of $0.9983\pm0.0016$ from 9257 pulse arrival times over 35 years. This is an estimate, not a theorem. The comparison assumes that other contributions such as mass loss or tidal dissipation are negligible at the accuracy of the test ([Pathak and Bagchi](https://arxiv.org/pdf/1712.06590v2), 2018, p. 2, note 1).

- **Timing inputs.** Tables 1–2 give $P_b=0.322997448918(3)$ days, $e=0.6171340(4)$ and mean advance $4.226585(4)$ degrees per year. The proper motion components are $-1.23(4)$ and $-0.83(4)$ milliarcseconds per year in right ascension and declination. Parentheses here indicate formal standard errors in the final digits. The time unit following (3) is $T_\odot=4.925490947$ microseconds.
- **Masses.** Section 4.3 reports $1.438\pm0.001$ and $1.390\pm0.001$ solar masses for pulsar and companion. There is a unit discrepancy: Table 2 prints $0.004307(4)$ for $\gamma$ under a millisecond label in both [the journal article](https://iopscience.iop.org/article/10.3847/0004-637X/829/1/55/pdf) and arXiv:1606.02744v1. Equation (17) with the reported masses puts the delay near $4.3$ milliseconds, not $0.0043$ milliseconds.
- **Correction.** The Galactic inputs in §4.1 include the Sun's Galactocentric radius $8.34\pm0.16$ kpc and circular speed $240\pm8$ km/s from [Reid et al.](https://arxiv.org/pdf/1401.5377v1) (2014, abstract). In units of $10^{-12}$, Weisberg and Huang give an observed derivative of $-2.423(1)$, a combined correction of $-0.025\pm0.004$ and an intrinsic derivative of $-2.398\pm0.004$. They identify distance as the principal uncertainty in the correction.
- **Prediction.** In the same units §5.1 gives $-2.40263\pm0.00005$ for the quadrupole prediction. The ratio above is the one reported in (23), not a recomputation from the rounded derivatives. The authors checked the uncertainty of the prediction using the joint covariance of $\gamma,\langle\dot\omega\rangle,P_b,e$.

For fixed input ranges, [interval operations](../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/interval-arithmetic/interval-arithmetic-operations.md) give a deterministic [enclosure](../../../Analysis/numerical-analysis/interval-arithmetic-and-certified-computation/interval-arithmetic/interval-evaluation-encloses-the-range.md) when the denominator range avoids zero. This is a different question from [propagating correlated measurement errors](../../quantities-and-measurement/propagation-of-measurement-uncertainty/measurement-function-linearized-variance.md). Marginal standard errors alone do not supply the joint covariance.
