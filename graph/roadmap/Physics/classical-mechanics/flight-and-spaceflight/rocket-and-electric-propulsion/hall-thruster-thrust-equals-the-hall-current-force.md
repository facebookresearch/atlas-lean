# Hall thruster thrust equals the Hall-current force

Give the acceleration zone $\Omega$ of a Hall thruster an arbitrary measure $\mu$ and take steady fields $E,B$ with values in $\mathbb R^3$. Write $A(f)=a\cdot f$ for the axial component with respect to any $a\in\mathbb R^3$, even zero. For a unit vector this is the usual signed component. Allow signed real charges $q,-e$ and real density fields $n_i,n_e$. Assume $B\ne 0$ everywhere. Define the electron drift and Hall current density by

$$
v_e=\frac{E\times B}{|B|^2},\qquad J_{\mathrm{Hall}}=-e n_e v_e.
$$

Neither $B$ nor $v_e$ need be perpendicular to $a$. Assume pointwise that:

- the plasma is quasi-neutral, $q n_i=e n_e$;
- the ion force density is purely electric, $f_i=q n_i E$;
- the axial electron forces balance, $A(-e n_e E+J_{\mathrm{Hall}}\times B)=0$.

Assume $A(f_i)$ and $A(J_{\mathrm{Hall}}\times B)$ are integrable and denote their integrals against $\mu$ by $F_i$ and $F_H$, respectively. Assume the signed forces on the magnets and body satisfy $F_{\mathrm{mag}}+F_H=0$ and $F_{\mathrm{body}}=F_{\mathrm{mag}}$.

**Theorem.** The axial ion force equals the axial Hall-current force:

$$
F_i=\int_\Omega A(q n_i E)\,d\mu=\int_\Omega A(J_{\mathrm{Hall}}\times B)\,d\mu=F_H.
$$

The axial body force is $F_{\mathrm{body}}=-F_i=-F_H$, and the thrust magnitude is $|F_{\mathrm{body}}|=|F_i|$.

**Proof.** The electrons experience the force density $-e n_e E - e n_e v_e \times B$, and its axial component vanishes by assumption. Quasi-neutrality turns $-e n_e E$ into $-q n_i E$, and the definition of the Hall current turns $-e n_e v_e \times B$ into $J_{\mathrm{Hall}} \times B$. So, axially, $q n_i E = J_{\mathrm{Hall}} \times B$ pointwise. Integrate over $\Omega$. By Newton's third law, the magnetic force of the Hall current on the field sources is equal and opposite to the force of the field on the Hall current.

This force-transfer identity does not determine $J_{\mathrm{Hall}}$, the discharge current or the efficiency. Those require a plasma transport model with anomalous electron mobility, and an electrical port model.

## Background

- [Thrust of an ion beam with divergence factor γ](ion-thrust.md)
- [Thrust efficiency](thrust-efficiency.md)

## Sources

- D. M. Goebel and I. Katz, *Fundamentals of Electric Propulsion: Ion and Hall Thrusters*, JPL Space Science and Technology Series, 2008, <https://descanso.jpl.nasa.gov/SciTechBook/series1/Goebel__cmprsd_opt.pdf>, Section 2.2, pp. 20–21. The source treats a transverse magnetic field and azimuthal drift (not read; unverified). The identity for arbitrary axis vectors without these geometric assumptions is proved here.
    - the force on unmagnetized ions $F_{\mathrm{ion}} = \int q n_i E$ (2.2-10) and the $E \times B$ electron drift (2.2-11);
    - the axial force balance on the electrons (2.2-12), with quasi-neutrality and $J_{\mathrm{Hall}} = -e n_e v_e$ (2.2-13);
    - $F_i = J_{\mathrm{Hall}} \times B$ (2.2-14), and the thrust on the magnets, equal in magnitude to $J_{\mathrm{Hall}} \times B = F_i$ (2.2-15).
