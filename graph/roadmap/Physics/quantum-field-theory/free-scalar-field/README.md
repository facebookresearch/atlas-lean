# Quantum field theory foundations: the free real scalar field

What distinguishes a quantum field from a single oscillator? A field probe samples a superposition of modes, while an energy measurement counts their occupations with different weights. A periodic box and a finite list of allowed modes let us see both facts without multiplying distributions or subtracting infinities.

## Before starting

Use natural units $\hbar=c=1$. You should be able to solve $\ddot q+\omega^2q=0$, expand a periodic function in complex exponentials, and apply a commutator to a ket. Review [Tong §2.1.1, the oscillator ladder](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS1.SSS1) and the [orthonormal oscillator eigenstates](../../quantum-mechanics/harmonic-oscillator-eigenstates/eigenstates-orthonormal-of-one-dim.md) if needed. We take the classical scalar field equation as input; for its variational origin, see [Tong §1.1, “The Dynamics of Fields”](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html#SS1).

## Reading order

### 1. Build the field

Pass from periodic classical waves to independent traveling-wave oscillators. Identify the vacuum, the occupation basis, and the common domain on which products make sense.

- [Periodic box data for a massive scalar mode](box-mode-data.md)

- [Fourier monomials are orthonormal on the unit torus](fourier-monomial-orthonormality.md)

- [Fourier waves are orthonormal in a periodic box](box-wave-orthonormality.md)

- [Klein–Gordon evolution of a finite box wave](classical-box-mode-equation.md)

- [Occupation kets and ladder maps on the finite-particle domain](occupation-domain-ladders.md)

- [The occupation shifts realize the bosonic ladder relations](occupation-ladder-relations.md)

- [A free real scalar field with a finite mode cutoff](finite-mode-scalar-field.md)

### 2. Test it with a probe

Smear the field against a real probe. Predict which cosine probe the cutoff cannot see, then compare its commutator with that of a retained probe.

- [The finite Fourier kernel for a spatial field probe](fourier-probe-projection.md)

- [The equal-time commutator projects onto the retained modes](projected-equal-time-commutator.md)

- [Smearing the equal-time field commutator](smeared-field-commutator.md)

### 3. Count the energy

Derive the Hamiltonian from the field integral. Work through the three-mode capstone, including two quanta in the same mode, and diagnose the failure at the top of an occupation-truncated ladder.

- [Creating a quantum raises the normal-ordered field energy](creation-energy-step.md)

- [Energy accounting for a free scalar field in a box](energy-of-field-quanta.md)

## From the free Hamiltonian to perturbative notation

Write $H_0$ for the free vacuum-subtracted Hamiltonian and $H_0+gW$ for its formal perturbation. The indeterminate $g$ counts powers of $W$. Free evolution assigns a phase to each occupation ket. The later operator goes on the left, and integrating over ordered times supplies the factorial when the integrand is constant. Follow the coefficient calculation and test it on a vacuum transition that detects reversing the order:

- [Perturbation theory at fixed order in a scalar box](expansion-in-the-coupling/README.md)

These are formal coefficients through order two, not a claim about unregulated interacting evolution.

For what changes when the field content or symmetry changes, continue to [quantum electrodynamics](../quantum-electrodynamics/README.md) or [partons and quantum chromodynamics](../partons-and-quantum-chromodynamics/README.md). A free neutral scalar is neither a photon nor a quark. The calculation here supplies notation, not either theory’s dynamics or an experimental prediction.
