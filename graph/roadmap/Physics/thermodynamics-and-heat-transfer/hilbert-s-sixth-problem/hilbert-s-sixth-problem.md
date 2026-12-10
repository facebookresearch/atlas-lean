# Hilbert's sixth problem

Hilbert's sixth problem, "Mathematical treatment of the axioms of physics", asks "to treat in the same manner, by means of axioms, those physical sciences in which mathematics plays an important part; in the first rank are the theory of probabilities and mechanics". The manner meant is that of the foundations of geometry. Hilbert adds two wishes. The logical investigation of the axioms of probability should be accompanied by "a rigorous and satisfactory development of the method of mean values in mathematical physics, and in particular in the kinetic theory of gases". And the limiting processes "which lead from the atomistic view to the laws of motion of continua" should be developed mathematically. The problem is a programme and has no single statement.

**The standard modern reading** has two parts.

*Probability.* In this reading the answer for the theory of probability is Kolmogorov's axioms of 1933. The events form a σ-algebra $\mathcal{F}$ of subsets of a set $\Omega$, and probability is a [measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md) $P$ on $\mathcal{F}$ with $P(\Omega) = 1$, that is, a [probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md). Random variables are measurable functions on $\Omega$, and their mean values are integrals with respect to $P$.

*From atoms to continua.* The second part is read as the derivation of the equations of fluid mechanics from Newton's laws for a large number of particles, with Boltzmann's kinetic equation as the step in between. The atomistic model is a gas of $N$ hard spheres of diameter $\varepsilon$ that move freely and collide elastically. The kinetic model is the Boltzmann equation

$$\partial_t f + v \cdot \nabla_x f = Q(f, f)$$

for the density $f(t, x, v)$ of the particles that are at the point $x$ with velocity $v$ at time $t$, where $Q$ is the [collision operator](../boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md), which acts on the variable $v$. The continuum models are the Euler and the Navier–Stokes equations for the density, the velocity and the temperature of a fluid.

**What is known.**

- *From particles to the Boltzmann equation.* [Lanford's theorem](lanford-theorem.md): in the Boltzmann–Grad limit $N \to \infty$, $N \varepsilon^{d-1} = 1$, the density of one sphere converges to the solution of the Boltzmann equation, when the spheres are independent at the initial time, on a time interval that is a fraction of the average time before the first collision of a sphere. A theorem of the same form holds for particles that repel each other through a smooth potential of short range, under conditions on the potential.
- *From the Boltzmann equation to fluids.* The collision operator conserves mass, momentum and energy and dissipates entropy, by the [H-theorem](../boltzmann-equation-and-the-h-theorem/boltzmann-h-theorem.md); these properties are the link to the equations of fluids. Golse and Saint-Raymond proved, for bounded collision kernels, that every limit point of the fluctuations of suitably scaled sequences of renormalized solutions of the Boltzmann equation, in the sense of DiPerna and Lions, is governed by a weak solution of the incompressible Navier–Stokes equations that satisfies an energy inequality. This weak solution is one in the sense of Leray when the initial data are well prepared, that is, when their scaled relative entropy converges to the kinetic energy of the initial velocity field. The same authors later extended the theorem to the collision kernels of hard cutoff potentials; the kernel of hard spheres, a limiting case, satisfies the hypothesis of that theorem.
- *What these leave open.* Lanford's theorem covers a short time only, and the limits that lead to the equations of fluids concern long times, so the two results above do not combine into a derivation of the equations of fluids from the motion of particles.

Hilbert's text names other tasks that this reading leaves aside, among them the derivation of the laws of motion of rigid bodies from those of continua, and the proof that the axioms of each physical theory are compatible.

## Depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Elastic Boltzmann collision operator](../boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md)
- [Boltzmann's H-theorem for the spatially homogeneous equation](../boltzmann-equation-and-the-h-theorem/boltzmann-h-theorem.md)
- [Lanford's theorem](lanford-theorem.md)

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 6, pp. 454–455. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- A. Kolmogoroff, *Grundbegriffe der Wahrscheinlichkeitsrechnung*, Ergebnisse der Mathematik und ihrer Grenzgebiete, Springer, 1933.
- I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-range Potentials*, Zurich Lectures in Advanced Mathematics, European Mathematical Society, 2013: Section 3.2 for the reading of Hilbert's problem and for the short time of validity, Theorems 4 and 5 for hard spheres and for potentials, Section 2.2 for the conservation laws and the entropy (numbering read in arXiv:1208.5753v2).
- O. E. Lanford III, *Time evolution of large classical systems*, in *Dynamical Systems, Theory and Applications*, Lecture Notes in Physics 38, Springer, 1975, pp. 1–111.
- F. Golse and L. Saint-Raymond, *The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels*, Invent. Math. 155 (2004), 81–161; statement read in its zbMATH review and in the authors' later paper, cited next.
- F. Golse and L. Saint-Raymond, *The incompressible Navier–Stokes limit of the Boltzmann equation for hard cutoff potentials*, J. Math. Pures Appl. 91 (2009), 508–552, which extends the theorem to hard cutoff potentials: Section 1 for what the paper of 2004 covers and for the kernel of hard spheres, Theorem 2.4 for the statement, and the remark that follows it for Leray solutions (read in arXiv:0808.0039v2).
- L. Saint-Raymond, *Hydrodynamic Limits of the Boltzmann Equation*, Lecture Notes in Mathematics 1971, Springer, 2009.
- A. S. Wightman, *Hilbert's sixth problem: mathematical treatment of the axioms of physics*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 147–240.
- A. N. Gorban and I. Karlin, *Hilbert's 6th problem: exact and approximate hydrodynamic manifolds for kinetic equations*, Bull. Amer. Math. Soc. 51 (2014), 187–246.
- Beside these sources, and settling nothing here: the preprints of Y. Deng, Z. Hani and X. Ma, *Long time derivation of the Boltzmann equation from hard sphere dynamics*, arXiv:2408.07818, and *Hilbert's sixth problem: derivation of fluid equations via Boltzmann's kinetic theory*, arXiv:2503.01800.
