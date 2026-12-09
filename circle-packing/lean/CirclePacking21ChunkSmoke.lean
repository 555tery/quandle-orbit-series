import CirclePacking21TablePilot
import CirclePacking21Chunk

/-! A two-chunk replay of the actual first root. The split-tree proof
is intentionally separated from the integer computation, as in the
full generated forest. -/
namespace CirclePacking21.ChunkSmoke

open CirclePacking21.Global CirclePacking21.Trace CirclePacking21.Table
open CirclePacking21.Chunk CirclePacking21.TablePilot
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def left : Box 7 :=
  ⟨![23387439104,23488102400,23655874560,24024973312,24863834112,24058527744,23689428992],
   ![23404216320,23521656832,23689428992,24058527744,24897388544,24092082176,23722983424]⟩

def right : Box 7 :=
  ⟨![23404216320,23488102400,23655874560,24024973312,24863834112,24058527744,23689428992],
   ![23420993536,23521656832,23689428992,24058527744,24897388544,24092082176,23722983424]⟩

def ltTree : Tree 7 7 := .cycle 0 [1,2,3,4,5,6,0]
def rtTree : Tree 7 7 := .split 1 23504879616
  (.cycle 0 [1,2,3,4,5,6,0]) (.cycle 0 [1,6,0])

theorem left_check : verify (weights hEntries dEntries) target ltTree left = true := by
  decide

theorem right_check : verify (weights hEntries dEntries) target rtTree right = true := by
  decide

theorem merged (P : (Fin 7 → ℝ) → Prop) (hp : Bridge P) :
    Covers P target CirclePacking21.Pilot.root := by
  apply merge P target _ 0 23404216320
  · rw [show leftBox CirclePacking21.Pilot.root 0 23404216320 = left by
      apply box_eq <;> intro i <;> fin_cases i <;> decide]
    exact chunk_sound P hp target left hEntries dEntries ltTree
      wall_checks pair_checks left_check
  · rw [show rightBox CirclePacking21.Pilot.root 0 23404216320 = right by
      apply box_eq <;> intro i <;> fin_cases i <;> decide]
    exact chunk_sound P hp target right hEntries dEntries rtTree
      wall_checks pair_checks right_check

#print axioms merged

end CirclePacking21.ChunkSmoke
