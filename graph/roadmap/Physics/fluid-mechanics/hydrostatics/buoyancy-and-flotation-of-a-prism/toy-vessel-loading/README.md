# Civilian naval architecture and marine engineering

Why can a toy ferry sit at the same waterline after its cargo is moved, yet have a different center of gravity? Work from a drawing to two loading records. You will need areas and volumes, weighted means, and the distinction between a force and its moment. All dimensions and observations below are illustrative, not measurements of a ship.

## 1. Draw the hull and name the loads

**Draw three views.** Draw a rigid, watertight rectangular box, 40 cm long, 20 cm wide and 12 cm high. In plan view mark the fore-and-aft centerline; in end view mark the horizontal waterline; in side view mark the bottom as the height datum. Put the length and width on different views so another reader can recover the waterplane area. The draft is the vertical distance from the bottom to that waterline for this upright, level box.

**Read the drawing as a curve.** Mark drafts of 3 and 4 cm on your end view. The corresponding volumes are 2.4 and 3.2 liters. Which part of the drawing makes that graph a straight line? Would a hull that widens with height have the same graph?

- [Displaced volume as a function of draft](displacement-volume-curve.md)
- [Draft lookup in a table of horizontal bands](band-table-draft-lookup.md)
- [When the band lookup inverts displaced volume](band-table-inverse-correctness.md)

Sketch the two bands from the lookup example and mark the waterline for 2400 cm³. Check it by adding the immersed volume in each band. What should the lookup report if the target exceeds the volume at the top?

**Separate forces from moments.** Draw weight downward through the center of gravity and buoyancy upward through the center of the displaced water. On a second sketch replace a longitudinal strip of hull by a beam: downward cargo loads and upward water loads act at different places. Balancing their totals is not a calculation of the strip's bending stress. For the distinction between end forces, moments and deformation, see [the beam-element example](../../../../elasticity-and-structures/beams-and-columns/end-forces-and-energy-of-a-hermite-beam-element.md). For force **and** torque balance, see OpenStax, *University Physics* vol. 1, [§12.1](https://openstax.org/books/university-physics-volume-1/pages/12-1-conditions-for-static-equilibrium).

## 2. Float the model and distinguish its possible motions

**Balance one state, then compare two.** Follow the [pressure law in depth coordinates](../../hydrostatic-pressure-in-a-fluid-column/hydrostatic-pressure-depth.md) through the [pressure force on the prism](../buoyancy-force.md) to the [submerged fraction under weight balance](../flotation-submerged-fraction.md). For the hollow box, the corresponding density ratio uses the *mean density of the loaded box*: divide its total mass by the full exterior volume, not by the volume of the wall material (Fitzpatrick, [“Equilibrium of Floating Bodies,” Eq. (2.16)](https://farside.ph.utexas.edu/teaching/336L/Fluidhtml/node27.html)). What properties of the water stay the same across the two loadings?

- [Displacement change between loadings](displacement-change-between-loadings.md)

**Ask what happens after a tilt.** Mark the midpoint of the displaced rectangular volume on the end view. This is the center of buoyancy for the uniform water in this example, not necessarily the center of gravity of the loaded box. Compare the forward and aft drafts to describe trim ([IMO resolution MSC.216(82), chapter II-1, regulation 2, definitions 9 and 13](https://wwwcdn.imo.org/localresources/en/KnowledgeCentre/IndexofIMOResolutions/MSCResolutions/MSC.216%2882%29.pdf)). To study heel, imagine applying a small external moment that tips the model sideways (FAO, [*Safety practices related to small fishing vessel stability*, §2, “Heel” and “Centre of buoyancy”](https://www.fao.org/4/i0625e/i0625e02a.pdf)). Neither trim nor heel follows from vertical force balance alone. On your sketch the immersed shape and the line of action of buoyancy can change. After the external moment is removed, do weight and buoyancy tend to restore the original orientation? Compare Fitzpatrick, *Fluid Mechanics*, [“Angular Stability of Floating Bodies,” Fig. 2.1](https://farside.ph.utexas.edu/teaching/336L/Fluidhtml/node29.html). A local restoring tendency is not a conclusion about large heel angles.

## 3. Compare resistance observations, then compare loadings

**Read a different pair of axes.** A hydrostatic curve plots displaced **volume against draft**. A resistance test pairs **force with speed through water**: see ITTC, [*Resistance Test*, 7.5-02-02-01, rev. 05 (2021), §3.5.4, p. 9](https://www.ittc.info/media/11780/75-02-02-01.pdf). For a model of a civilian ferry, suppose a classroom data sheet gives 0.10 N at 0.25 m/s and 0.32 N at 0.50 m/s at the same loading. Label the axes and plot the two points. They record a difference of 0.22 N; they do not determine the curve between the points, separate viscous resistance from wave-making, or predict full-scale performance. The same procedure treats speed coverage in §3.5.2, component analysis in §§3.6.1–3.6.2 and extrapolation in §3.6.3. The [flat-plate boundary-layer reading](../../../boundary-layers-and-turbulence/laminar-boundary-layers/existence-and-uniqueness-of-the-blasius-solution.md) treats a viscous-flow idealization, not the total resistance of this hull.

**Compare two loading choices.** Write each loading as a loading record: the empty hull, 2.40 kg with its center 4 cm above the bottom, then a list of payloads, here one 0.80 kg payload centered 2 cm (low load) or 10 cm (high load) above the bottom. Before doing the arithmetic, predict which comparisons change the draft and which change the vertical mass moment. Then fold each list into a total mass and a first moment about the bottom, use the drawing's waterplane for the drafts, and check your empty, low-load and high-load rows against the [worked toy-ferry table](equal-displacement-different-gravity-centers.md#worked-comparison-a-toy-ferry). Repeat with heights measured from a plane 4 cm above the bottom, so that the low payload has a negative height: which numbers change, and which comparison does not? Report the assumption you would lose if the model touched the tank bottom. Flotation alone establishes neither stability nor seaworthiness; flooding, nonuniform density and dynamic sea states are outside the model.

- [Total mass and first vertical moment of a loading record](loading-record-mass-and-moment.md)
- [What the loading fold has counted after each entry](loading-record-prefix-invariant.md)
- [How height changes move the loaded center of mass](loading-record-relocation.md)
- [Equal displacement, different centers of gravity](equal-displacement-different-gravity-centers.md)

## Where the course sequence comes from

Michigan's [Naval Architecture and Marine Engineering course bulletin](https://name.engin.umich.edu/courses/) places marine structures in NAVARCH 210, hydrostatics, trim and stability in 270, and resistance components and model testing in 321, which lists introductory fluid mechanics as an advisory prerequisite. Strathclyde's [BEng in Naval Architecture & Marine Engineering](https://www.strath.ac.uk/courses/undergraduate/navalarchitecturemarineengineeringbeng/) pairs drawing, cross-section calculations and weight estimates in *Analysis Tools for Marine Design*, then treats trim and stability and the measurement and modeling of resistance. These activities use that progression; they are not either university's syllabus or operating instructions for a vessel.

- [Horizontal Band Draft](horizontal-band-draft.md)

- [Horizontal Band Index](horizontal-band-index.md)

- [Horizontal Band Volume](horizontal-band-volume.md)
