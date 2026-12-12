# Elitzur–Vaidman interaction-free measurement

**Theorem (Elitzur–Vaidman 1993; Kwiat et al. 1995).** In a balanced Mach–Zehnder interferometer, an absorbing object in one arm is detected without absorption with probability $1/4$; in the $N$-stage Zeno version, whose beam splitters rotate the photon's state by $\pi/(2N)$, the object is detected without absorption with probability $\cos^{2N}(\pi/2N) \ge 1 - \pi^2/4N$, which tends to $1$.

Setting. A single photon is modelled in the two-dimensional Hilbert space $\mathbb{C}^2$ with orthonormal basis $|1\rangle, |2\rangle$ (the two paths, or the two polarizations in the Zeno version). An ideal opaque object in path $2$ acts, at each pass, as a projective measurement $\{P_1, P_2\}$ with $P_i = |i\rangle\langle i|$: outcome $2$ means absorption, which ends the experiment, and outcome $1$ leaves the state $P_1\psi/\|P_1\psi\|$. Probabilities follow the Born rule.

1. (Single stage.) Let $B = \frac{1}{\sqrt 2}\begin{pmatrix} 1 & i \\ i & 1 \end{pmatrix}$ be a lossless $50/50$ beam splitter, the photon entering in $|1\rangle$, passing $B$, the arms, and $B$ again, with detectors $D_1$ (port $|1\rangle$) and $D_2$ (port $|2\rangle$).
    - Without the object, $B^2 |1\rangle = i|2\rangle$: the photon reaches $D_2$ with probability $1$, so $D_1$ is the dark port.
    - With the object in arm $2$, the photon is absorbed with probability $\frac12$, reaches $D_2$ with probability $\frac14$, and reaches the dark port $D_1$ with probability $\frac14$. A click at $D_1$ certifies the presence of the object although the photon was not absorbed by it.
2. ($N$-stage Zeno interferometer.) Let $N \ge 1$, $\theta = \pi/(2N)$, and $R_\theta = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$ the step applied once per cycle, a beam splitter with amplitude reflectivity $\cos\theta$ (reflectivity $\cos^2\theta$). The photon starts in $|1\rangle$ and makes $N$ cycles.
    - Without the object, $R_\theta^N |1\rangle = R_{\pi/2}|1\rangle = |2\rangle$: the photon ends in $|2\rangle$ with probability $1$.
    - With the object acting after each step, the photon survives all $N$ cycles, ending in $|1\rangle$, with probability

    $$
    P_N = \cos^{2N}\!\Big(\frac{\pi}{2N}\Big),
    $$

    and is absorbed otherwise. For $N \ge 2$, $P_N \ge 1 - \pi^2/(4N)$, so $P_N \to 1$ as $N \to \infty$: the object is detected, by the photon ending in $|1\rangle$ instead of $|2\rangle$, with probability tending to $1$, while the probability of absorption tends to $0$.

## Depends on

None.

## Proof depends on

None.

## Remarks

For part 2, $\cos^2\theta = 1 - \sin^2\theta \ge 1 - \theta^2$, and Bernoulli's inequality, valid since $\theta^2 \le 1$ for $N \ge 2$, gives $(1 - \theta^2)^N \ge 1 - N\theta^2 = 1 - \pi^2/(4N)$. The model is the textbook idealization: lossless optics, perfect detectors and a perfectly absorbing object. Kwiat, Weinfurter, Herzog, Zeilinger and Kasevich proposed and realized the Zeno version with polarization rotators and a polarizing beam splitter. Penrose uses the single-stage experiment to illustrate null measurements, in which information is gained from an event that does not happen.

## Sources

- A. C. Elitzur and L. Vaidman, "Quantum mechanical interaction-free measurements", *Foundations of Physics* 23 (1993), 987–997. https://doi.org/10.1007/BF00736012
- P. Kwiat, H. Weinfurter, T. Herzog, A. Zeilinger and M. A. Kasevich, "Interaction-free measurement", *Physical Review Letters* 74 (1995), 4763–4766. https://doi.org/10.1103/PhysRevLett.74.4763
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, §22.7 (null measurements; helicity).
