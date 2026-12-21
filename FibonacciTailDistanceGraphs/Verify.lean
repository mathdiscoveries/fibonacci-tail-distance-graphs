module

public import FibonacciTailDistanceGraphs

/-!
# Verification Harness (`FibonacciTailDistanceGraphs`)

Explicit `#check` and `#print axioms` audit covering all 14 compared theorems
(9 core + 5 auxiliary) plus 29 supporting library declarations.
-/

#check @FibonacciTailDistanceGraphs.four_coloring_period_two_fib
#print axioms FibonacciTailDistanceGraphs.four_coloring_period_two_fib

#check @FibonacciTailDistanceGraphs.not_four_colorable
#print axioms FibonacciTailDistanceGraphs.not_four_colorable

#check @FibonacciTailDistanceGraphs.fib_mul_phi_eq
#print axioms FibonacciTailDistanceGraphs.fib_mul_phi_eq

#check @FibonacciTailDistanceGraphs.fiveColoring_isProper
#print axioms FibonacciTailDistanceGraphs.fiveColoring_isProper

#check @FibonacciTailDistanceGraphs.exact_five_colors_of_ge_four
#print axioms FibonacciTailDistanceGraphs.exact_five_colors_of_ge_four

#check @FibonacciTailDistanceGraphs.not_five_colorable_two_on_thirteen
#print axioms FibonacciTailDistanceGraphs.not_five_colorable_two_on_thirteen

#check @FibonacciTailDistanceGraphs.witnessColoring36
#print axioms FibonacciTailDistanceGraphs.witnessColoring36

#check @FibonacciTailDistanceGraphs.witnessColoring36_isProper
#print axioms FibonacciTailDistanceGraphs.witnessColoring36_isProper

#check @FibonacciTailDistanceGraphs.five_colorable_three_on_thirty_six
#print axioms FibonacciTailDistanceGraphs.five_colorable_three_on_thirty_six

#check @FibonacciTailDistanceGraphs.not_five_colorable_three
#print axioms FibonacciTailDistanceGraphs.not_five_colorable_three

#check @FibonacciTailDistanceGraphs.sixColoring_isProper
#print axioms FibonacciTailDistanceGraphs.sixColoring_isProper

#check @FibonacciTailDistanceGraphs.exact_six_colors_two_and_three
#print axioms FibonacciTailDistanceGraphs.exact_six_colors_two_and_three

#check @FibonacciTailDistanceGraphs.not_four_colorable_at_threshold
#print axioms FibonacciTailDistanceGraphs.not_four_colorable_at_threshold

#check @FibonacciTailDistanceGraphs.four_colorable_below_threshold
#print axioms FibonacciTailDistanceGraphs.four_colorable_below_threshold

#check @FibonacciTailDistanceGraphs.finite_four_colorable_iff
#print axioms FibonacciTailDistanceGraphs.finite_four_colorable_iff

#check @FibonacciTailDistanceGraphs.Threshold.Across.residue
#print axioms FibonacciTailDistanceGraphs.Threshold.Across.residue

#check @FibonacciTailDistanceGraphs.Threshold.bits_eq
#print axioms FibonacciTailDistanceGraphs.Threshold.bits_eq

#check @FibonacciTailDistanceGraphs.Threshold.classify
#print axioms FibonacciTailDistanceGraphs.Threshold.classify

#check @FibonacciTailDistanceGraphs.Threshold.column_construction
#print axioms FibonacciTailDistanceGraphs.Threshold.column_construction

#check @FibonacciTailDistanceGraphs.Threshold.column_order
#print axioms FibonacciTailDistanceGraphs.Threshold.column_order

#check @FibonacciTailDistanceGraphs.Threshold.construct
#print axioms FibonacciTailDistanceGraphs.Threshold.construct

#check @FibonacciTailDistanceGraphs.Threshold.coord_pos
#print axioms FibonacciTailDistanceGraphs.Threshold.coord_pos

#check @FibonacciTailDistanceGraphs.Threshold.coord_step
#print axioms FibonacciTailDistanceGraphs.Threshold.coord_step

#check @FibonacciTailDistanceGraphs.Threshold.coordinates
#print axioms FibonacciTailDistanceGraphs.Threshold.coordinates

#check @FibonacciTailDistanceGraphs.Threshold.end_levels
#print axioms FibonacciTailDistanceGraphs.Threshold.end_levels

#check @FibonacciTailDistanceGraphs.Threshold.even_construction
#print axioms FibonacciTailDistanceGraphs.Threshold.even_construction

#check @FibonacciTailDistanceGraphs.Threshold.fib_parity
#print axioms FibonacciTailDistanceGraphs.Threshold.fib_parity

#check @FibonacciTailDistanceGraphs.Threshold.flip_mark
#print axioms FibonacciTailDistanceGraphs.Threshold.flip_mark

#check @FibonacciTailDistanceGraphs.Threshold.impossible
#print axioms FibonacciTailDistanceGraphs.Threshold.impossible

#check @FibonacciTailDistanceGraphs.Threshold.level_step
#print axioms FibonacciTailDistanceGraphs.Threshold.level_step

#check @FibonacciTailDistanceGraphs.Threshold.obstruction
#print axioms FibonacciTailDistanceGraphs.Threshold.obstruction

#check @FibonacciTailDistanceGraphs.Threshold.paint_across
#print axioms FibonacciTailDistanceGraphs.Threshold.paint_across

#check @FibonacciTailDistanceGraphs.Threshold.paint_vertical
#print axioms FibonacciTailDistanceGraphs.Threshold.paint_vertical

#check @FibonacciTailDistanceGraphs.Threshold.parameters
#print axioms FibonacciTailDistanceGraphs.Threshold.parameters

#check @FibonacciTailDistanceGraphs.Threshold.path_ends
#print axioms FibonacciTailDistanceGraphs.Threshold.path_ends

#check @FibonacciTailDistanceGraphs.Threshold.path_parity
#print axioms FibonacciTailDistanceGraphs.Threshold.path_parity

#check @FibonacciTailDistanceGraphs.Threshold.required
#print axioms FibonacciTailDistanceGraphs.Threshold.required

#check @FibonacciTailDistanceGraphs.Threshold.separation
#print axioms FibonacciTailDistanceGraphs.Threshold.separation

#check @FibonacciTailDistanceGraphs.Threshold.short_step
#print axioms FibonacciTailDistanceGraphs.Threshold.short_step

#check @FibonacciTailDistanceGraphs.Threshold.three_levels
#print axioms FibonacciTailDistanceGraphs.Threshold.three_levels

#check @FibonacciTailDistanceGraphs.restrict_four_coloring
#print axioms FibonacciTailDistanceGraphs.restrict_four_coloring

#check @FibonacciTailDistanceGraphs.not_five_colorable_three_on_thirty_seven
#print axioms FibonacciTailDistanceGraphs.not_five_colorable_three_on_thirty_seven

#check @FibonacciTailDistanceGraphs.five_colorable_two_on_twelve
#print axioms FibonacciTailDistanceGraphs.five_colorable_two_on_twelve
