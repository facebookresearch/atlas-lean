# Hilbert's sixth problem: mathematical treatment of the axioms of physics

Hilbert's sixth problem asks for an axiomatic treatment of the physical sciences in which mathematics plays an important part, first of all the theory of probability and mechanics. In its standard modern reading it has two parts. For probability the answer is Kolmogorov's axioms: a probability is a measure of total mass $1$ on a σ-algebra of events. For mechanics the task is to derive the equations of fluids from Newton's laws for a gas of many particles, through Boltzmann's kinetic equation. Lanford's theorem derives the Boltzmann equation from the motion of hard spheres for a short time. For bounded collision kernels, a theorem of Golse and Saint-Raymond says that the limit points of the suitably scaled fluctuations of renormalized solutions of the Boltzmann equation are governed by weak solutions of the incompressible Navier–Stokes equations, which are Leray's weak solutions when the initial data are well prepared.

Hilbert asks "to treat in the same manner, by means of axioms, those physical sciences in which mathematics plays an important part; in the first rank are the theory of probabilities and mechanics", the manner being that of the foundations of geometry (Problem 6, pp. 454–455). He asks for a rigorous development of the method of mean values in the kinetic theory of gases, and of the limiting processes that lead from the atomistic view to the laws of motion of continua. The problem is a programme, and it has no single statement.

## Idea

A litre of air holds more than $10^{22}$ molecules. Nobody follows them one by one. A fluid is described instead by a few functions of place and time: its density, its velocity, its temperature. Between the two descriptions stands Boltzmann's: a function $f(t, x, v)$ that says how many molecules near the point $x$ have a velocity near $v$. It changes because molecules fly on, which moves $f$ in $x$, and because they collide, which changes $f$ in $v$. To count the collisions Boltzmann assumed that two molecules about to collide are independent of each other. With this assumption the equation lets entropy only grow, although the motion of the molecules can be run backwards.

The problem is to turn this picture into theorems. The first step needs a precise notion of probability, since the positions and velocities of the molecules are random; Kolmogorov's axioms supply it, and they make the mean values Hilbert speaks of into integrals. The second step is a limit: more and more spheres, smaller and smaller, so that each sphere still meets about one other per unit of time. Lanford showed that in this limit the independence assumed at the start persists, for a short time, and the Boltzmann equation follows. The third step is another limit, in which collisions become so frequent that the gas is close to equilibrium near every point. For small fluctuations around an equilibrium and for bounded collision kernels, Golse and Saint-Raymond showed that what appears in this limit is a weak solution of the incompressible Navier–Stokes equations.

## Statements

- [Hilbert's sixth problem](hilbert-s-sixth-problem.md)
- [Lanford's theorem](lanford-theorem.md): the Boltzmann equation as the limit of the motion of hard spheres, for a short time

## Background

- [Probability measures](../../../Probability/foundations/probability-measures/README.md): Kolmogorov's notion of probability
- [Measures](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/README.md): countable additivity, on which the axioms rest
- [Kolmogorov extension theorem](../../../Probability/foundations/kolmogorov-extension-theorem/README.md): the theorem that builds the processes of the theory from the axioms

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 6, pp. 454–455. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- A. Kolmogoroff, *Grundbegriffe der Wahrscheinlichkeitsrechnung*, Ergebnisse der Mathematik und ihrer Grenzgebiete, Springer, 1933.
- I. Gallagher, L. Saint-Raymond and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-range Potentials*, Zurich Lectures in Advanced Mathematics, European Mathematical Society, 2013 (read in arXiv:1208.5753v2).
- F. Golse and L. Saint-Raymond, *The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels*, Invent. Math. 155 (2004), 81–161, as cited on the page on the problem.
- A. S. Wightman, *Hilbert's sixth problem: mathematical treatment of the axioms of physics*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 147–240.
