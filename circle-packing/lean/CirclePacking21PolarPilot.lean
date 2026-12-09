import CirclePacking21Polar
import CirclePacking21TablePilot

/-! End-to-end exclusion of the first original localization box, expressed
in the ordered polar representation. No arbitrary matrix premise. -/
namespace CirclePacking21.PolarPilot

open CirclePacking21.Global CirclePacking21.Chunk
open CirclePacking21.TablePilot CirclePacking21.Polar

theorem pilot_cover : Covers Feasible target CirclePacking21.Pilot.root :=
  chunk_sound Feasible (bridge alpha_check) target CirclePacking21.Pilot.root
    hEntries dEntries tree wall_checks pair_checks pilot_check

theorem pilot_excluded (x : Fin 7 → ℝ)
    (hx : InBox CirclePacking21.Pilot.root x) (hp : Feasible x) : False := by
  have h1 := (hx 0).2
  have h2 := (pilot_cover x hx hp 0).1
  norm_num [CirclePacking21.Pilot.root, target] at h1 h2
  linarith

#print axioms pilot_excluded

end CirclePacking21.PolarPilot
