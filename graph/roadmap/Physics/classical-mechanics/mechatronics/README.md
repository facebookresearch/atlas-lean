# Mathematics of mechatronics

A positioning stage has a motor, a transmission, a moving load, a sensor and a digital controller. Which way does the shaft turn? How far can it move between encoder ticks? Will a model fitted at low speed predict a flexible shaft's resonance? The two paths below use the same machine to ask progressively harder questions. They are reading orders, not two copies of the underlying mathematics.

## Reading paths

- [Undergraduate: from a voltage command to measured motion](undergraduate.md). Build the plant from force and circuit balances, attach a sensor, close the loop and compare sampled predictions with measurements.
- [Graduate: from an identified plant to constrained motion](graduate.md). Decide what a sensor can identify or observe, account for flexible and nonlinear dynamics, and design motion subject to actuator and uncertainty limits.

## Models and mathematical results

- [A count-window error bound for encoder velocity](fixed-window-encoder-speed-error-bound.md)
- [Benchtop positioning stage with a geared DC motor and incremental encoder](benchtop-positioning-stage-model.md)
- [Fixed-window incremental encoder speed estimate](fixed-window-incremental-encoder-speed-estimate.md)
- [Joint torque limits as intervals of path acceleration](actuator-torque-limits-along-a-prescribed-path.md)
- [Motor-side antiresonance of a flexible drive](motor-side-antiresonance-of-a-flexible-shaft.md)
- [Rotor inertia reflected through a rigid gear](reflected-inertia-through-a-rigid-gear.md)
- [Two-inertia flexible-shaft model of the stage](two-inertia-flexible-shaft-model.md)
- [Voltage-to-speed transfer of an armature-controlled motor](armature-voltage-to-speed-transfer-function.md)

## Two-inertia flexible-shaft model of the stage

- [State-space form of the two-inertia flexible-shaft model](two-inertia-flexible-shaft-state-space.md)

## Curriculum sources

The undergraduate sequence follows the [University of Waterloo's Mechatronics Engineering curriculum](https://academic-calendar-archive.uwaterloo.ca/undergraduate-studies/2023-2024/page/ENG-Mechatronics-Engineering.html), particularly measurement, sensors, actuators, machine dynamics and digital control. The graduate path uses the [Chalmers MSc in Systems, Control and Mechatronics](https://www.chalmers.se/en/education/your-studies/find-course-and-programme-syllabi/programme-overview/MPSYS/?acYear=2024%2F2025&year=1) and the [University of Michigan graduate control courses](https://controls.engin.umich.edu/control-courses/). These are examples of curricula, not a claim that every listed elective is required. Individual result pages cite the sources for their mathematics.
