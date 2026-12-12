# Nuclear science and engineering: an undergraduate reading path

How do you get from counting individual events to interpreting a spectrum, a dose quantity, or a month's electricity production? This eight-term path follows those questions through nuclear physics, instruments, materials, thermal systems, and public data. It starts with high-school algebra and chemistry. It is a mathematical companion to a civilian engineering curriculum, not a laboratory qualification or an accredited degree plan.

## Year 1: units, models, and data

1. **Fall: mathematics and the physical sciences.** Take single-variable calculus, mechanics, introductory college chemistry, and scientific programming. Start with [quantities and units](../../quantities-and-measurement/engineering-isq-dimensions-and-unit-conversions/README.md). Draw up a data dictionary that distinguishes energy from power, and a count from a count rate. Check each conversion by changing units and converting back.
2. **Spring: fields and nuclei.** Add electricity and magnetism, multivariable calculus, linear algebra, and rest energy. Read the nuclear-composition and binding-energy pages below. Explain why carbon-12 and carbon-13 have the same chemical symbol, why a mass number is not a mass in kilograms, and why substituting a neutral-atom mass into a formula for a bare nucleus changes the result. Hand in a calculation for helium-4 with every mass convention stated.

## Year 2: random events and their measurement

3. **Fall: quantum physics, probability, and decay.** Study energy levels, ordinary differential equations, and random variables before [radioactive survival](../radioactive-change/binomial-survival-of-independently-decaying-atoms.md) and the [Poisson model for counts](../radioactive-change/poisson-law-of-counts-from-a-steady-source.md). Use the Rutherford–Geiger counts in the latter reading: fit a Poisson mean from the total counts and the number of equal observation intervals. Predict how many intervals should contain exactly three counts and compare with the observed 525. Explain why [activity in becquerels](activity-as-expected-disintegration-rate.md) is not the count rate of an arbitrary detector.
4. **Spring: instruments, statistics, and numerical work.** Combine [radiation metrology](../../quantities-and-measurement/radiation-metrology/README.md) with [uncertainty propagation](../../quantities-and-measurement/propagation-of-measurement-uncertainty/README.md). Analyze archived spectra alongside a background-only observation. Compare peak widths as a fraction of peak energy; state and justify a criterion before deciding whether two apparent peaks are resolved. For stable independent Poisson counts, distinguish what doubling the observation time does to the expected count, expected rate, and relative counting uncertainty. No source handling is required.

## Year 3: materials, thermal systems, and radiation protection

5. **Fall: solids, fluids, and heat.** Couple mechanics of materials to [linear elastostatics](../../elasticity-and-structures/linear-elastostatics/README.md), [flow in pipes](../../fluid-mechanics/pipe-flow-networks/README.md), and [series thermal resistance](../../thermodynamics-and-heat-transfer/thermal-resistance-of-layers-and-films-in-series/README.md). For an ordinary heat-exchanger wall, sketch the temperature drops and identify which measurements would test a constant-property model. Distinguish a material property from a geometry-dependent resistance. Compare elastic loading, corrosion and radiation damage as distinct reasons a material model can cease to apply.
6. **Spring: energy systems, protection, and engineering judgment.** Draw the civilian power station as an energy balance: thermal input, electrical output, internal electricity use, and heat rejected. Explain the roles of fission heat, coolant, turbine, generator, condenser and heat sink in words. Distinguish decay heat after shutdown from electricity sent to the grid. On a separate schematic identify the different purposes of cooling, containment and independent protective barriers without specifying operating settings. Use the [open-system first law](../../thermodynamics-and-heat-transfer/thermodynamic-systems-and-cycles/open-first-law-with-kinetic-and-potential-energy.md), [heat-exchanger balances](../../thermodynamics-and-heat-transfer/heat-exchangers/README.md), [the ideal Rankine steam cycle](../../../Chemistry/chemical-thermodynamics/rankine-cycle/thermal-efficiency-of-the-ideal-rankine-cycle.md), and [plant accounting](../../thermodynamics-and-heat-transfer/power-plant-accounting/README.md). In a separate protection exercise, distinguish energy imparted per unit mass, radiation-weighted tissue dose, and effective dose for reference persons. Explain why the last one is not an individual risk estimate.

## Year 4: interpretation and design review

7. **Fall: choose an application studio.** In imaging, use the [CT log-ratio model](../../tomographic-imaging/monochromatic-ct-attenuation/attenuation-log-ratio.md) and its [two-energy counterexample](../../tomographic-imaging/monochromatic-ct-attenuation/mixture-log-ne-mean.md) to identify a failed modeling assumption. In environmental measurement, compare archived background-count observations of different durations using the [background subtraction model](../../quantities-and-measurement/radiation-counting-and-detector-response/optimal-counting-time-split-source-background.md). Explain which additional information would be needed to interpret counts as a [volume activity concentration](volume-activity-concentration.md). In either studio, submit a reproducible plot, a unit check, an uncertainty estimate, and one conclusion the measurements do not support.
8. **Spring: systems capstone and public communication.** Independently audit a published operating statistic. From [EIA Monthly Energy Review, Table 8.1](https://www.eia.gov/totalenergy/data/monthly/pdf/sec8_3.pdf), take U.S. nuclear net generation for January, February, and March 2024. Determine the quarter's mean electrical output from total energy using 24 hours per calendar day. Compare it with a simple average of the three monthly means. Then test whether the displayed end-of-month net summer capacity reproduces EIA's published capacity factor. Read the footnotes and [section 8, Note 2, “Nuclear Capacity”](https://www.eia.gov/totalenergy/data/monthly/pdf/sec8_n.pdf): EIA changed its capacity-factor method in 2008. Deliver the source rows, units, release vintage, and a one-page data-audit memo distinguishing capacity factor from thermal efficiency. Include a plain-language paragraph on safety responsibilities, waste stewardship and what aggregate electricity data cannot tell a host community.

**Capstone check.** The table is revised over time. In the November 2026 edition (p. 197), the three entries are 69,080, 64,584 and 63,346 million kWh. The quarter has 2,184 calendar hours, including February 29; dividing their sum by those hours gives about 90.21 GW. The unweighted mean of the three monthly means is 90.26 GW: it gives the shorter February the same weight as January and March. In February the ratio computed with the displayed 95.706 GW rating is about 97.0%, not EIA's reported 95.4%. Record that distinction rather than modifying the data to force agreement.

## Foundational pages

- [Nuclide notation and nucleon bookkeeping](nuclide-notation-and-nucleon-bookkeeping.md)
- [Mass defect and nuclear binding energy](mass-defect-and-nuclear-binding-energy.md)
- [Activity as the expected number of disintegrations per second](activity-as-expected-disintegration-rate.md)
- [Volume activity concentration](volume-activity-concentration.md)

## Further reading

- [MIT Course 22 undergraduate degree chart](https://catalog.mit.edu/degree-charts/nuclear-science-engineering-course-22/), for the roles of computation, thermal fluids, materials, detection and design in an engineering program. The sequence here is not MIT's degree chart.
- [OpenStax, *University Physics*, volume 3, chapter 10](https://openstax.org/books/university-physics-volume-3/pages/10-introduction), for nuclei and radioactive change.
- [U.S. Nuclear Regulatory Commission, *Decommissioning of Nuclear Facilities*](https://www.nrc.gov/waste/decommissioning.html), for lifecycle responsibilities and the role of public participation.
- D. L. Bailey and colleagues, eds., [*Nuclear Medicine Physics: A Handbook for Teachers and Students*](https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf), chapters 3, 5, 8 and 10, for protection quantities, measurement statistics and detector response.

- [Composition of a nucleus](nuclide.md)

- [Are Isotopes](are-isotopes.md)

- [Nuclear binding energy](binding-energy.md)

- [Binding energy per nucleon](binding-energy-per-nucleon.md)
