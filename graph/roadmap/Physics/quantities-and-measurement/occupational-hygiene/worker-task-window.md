# A worker, task, instrument and observation window

A personal exposure observation records whose air was sampled, what the worker was doing, where the inlet was, what the instrument measures and when it measured it. The reading alone does not specify the quantity of interest.

Suppose the question is the mean airborne mass concentration of a specified particulate in worker A's breathing zone during a packing shift. The **measurand** is that quantity, not “dust,” the pump display or the mass on a filter. It is not the mass the worker inhaled. Use a worker code; identify the shift, task, agent or particle fraction, sampler and method, inlet location, clock and units. Keep the original indication, the reported value or qualifier, and the calibration record together.

For example, “A, packing bench, 09:00–09:30, personal lapel inlet, particulate filter P, result in mg/m³” identifies a different observation from the same filter on a wall. If A leaves the bench, record the task change even if the pump keeps running. One filter spanning two tasks gives one combined result, not a separate result for each task. A point reading has a time stamp, not thirty minutes of support.

Use elapsed time from shift start, in one unit. Write a window as $[a,b)$ with $0\le a<b\le T$ on a shift of positive duration $T$. Its duration is $b-a$. The half-open convention assigns a shared boundary to just one window. Record stops explicitly; a blank entry is not a measured zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- [JCGM 200:2012, *International Vocabulary of Metrology*, §2.3, measurand, notes 1 and 4](https://jcgm.bipm.org/vim/en/2.3.html): specify the quantity, not just the substance.
- [OSHA Technical Manual, Section II, chapter 1 (2023), III.A “Develop Documentation Throughout Onsite Activities,” III.B “On-Site Sampling Plan Adjustments and Sampling Protocol” and III.D “Overview of the Sampling Process”](https://www.osha.gov/otm/section-2-health-hazards/chapter-1): personal placement, activities and timing. The half-open timeline is a bookkeeping convention.
