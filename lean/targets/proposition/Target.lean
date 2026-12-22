import Mathlib

structure TrackCertificate where
  blue : List ℕ
  deletedFirst : ℕ × ℕ
  deletedSecond : ℕ × ℕ
  firstPath : List ℕ
  secondPath : List ℕ

def trackPair (u v : ℕ) : ℕ × ℕ := (min u v, max u v)

def trackPairs (w : List ℕ) (closed : Bool) : List (ℕ × ℕ) :=
  (w.zip (if closed then w.rotate 1 else w.drop 1)).map fun p => trackPair p.1 p.2

def certificateHolds (row : TrackCertificate) : Prop :=
  let t := row.blue.length
  let red := List.range t
  let left := row.deletedFirst
  let right := row.deletedSecond
  let remaining := (trackPairs red true ++ trackPairs row.blue true).erase left |>.erase right
  let endpoints := [left.1, left.2, right.1, right.2]
  let connects := fun path : List ℕ =>
    ∃ a ∈ [left.1, left.2], ∃ b ∈ [right.1, right.2],
      (path.head? = some a ∧ path.getLast? = some b) ∨
      (path.head? = some b ∧ path.getLast? = some a)
  row.blue.Perm red ∧ row.firstPath.Perm red ∧ row.secondPath.Perm red ∧
    endpoints.Nodup ∧ connects row.firstPath ∧ connects row.secondPath ∧
    ([row.firstPath.head?, row.firstPath.getLast?, row.secondPath.head?, row.secondPath.getLast?]).Perm
      (endpoints.map some) ∧
    (trackPairs row.firstPath false ++ trackPairs row.secondPath false).Perm remaining

def exchangeTable : List TrackCertificate :=
  [⟨[0, 1, 3, 4, 2], trackPair 4 0, trackPair 1 3, [0, 1, 2, 4, 3], [4, 3, 2, 0, 1]⟩,
   ⟨[0, 2, 4, 1, 3], trackPair 0 1, trackPair 2 4, [0, 2, 1, 3, 4], [1, 4, 0, 3, 2]⟩,
   ⟨[0, 1, 2, 4, 5, 3], trackPair 0 5, trackPair 2 4, [0, 1, 2, 3, 5, 4], [5, 4, 3, 0, 1, 2]⟩,
   ⟨[0, 1, 3, 5, 2, 4], trackPair 0 5, trackPair 1 3, [0, 1, 2, 5, 4, 3], [5, 3, 2, 4, 0, 1]⟩,
   ⟨[0, 1, 3, 5, 2, 4], trackPair 0 5, trackPair 2 4, [5, 3, 2, 1, 0, 4], [0, 1, 3, 4, 5, 2]⟩,
   ⟨[0, 1, 3, 5, 2, 4], trackPair 2 3, trackPair 0 4, [3, 5, 0, 1, 2, 4], [2, 5, 4, 3, 1, 0]⟩,
   ⟨[0, 1, 3, 5, 2, 4], trackPair 3 4, trackPair 2 5, [4, 2, 3, 1, 0, 5], [3, 5, 4, 0, 1, 2]⟩,
   ⟨[0, 1, 3, 5, 4, 2], trackPair 0 5, trackPair 1 3, [0, 1, 2, 4, 5, 3], [5, 4, 3, 2, 0, 1]⟩,
   ⟨[0, 1, 3, 5, 4, 2], trackPair 1 2, trackPair 3 5, [1, 0, 5, 4, 2, 3], [2, 0, 1, 3, 4, 5]⟩,
   ⟨[0, 2, 4, 1, 5, 3], trackPair 0 5, trackPair 2 4, [0, 1, 2, 3, 5, 4], [5, 1, 4, 3, 0, 2]⟩,
   ⟨[0, 2, 4, 1, 5, 3], trackPair 0 5, trackPair 1 4, [5, 3, 0, 1, 2, 4], [0, 2, 3, 4, 5, 1]⟩,
   ⟨[0, 1, 4, 5, 2, 3], trackPair 0 1, trackPair 2 5, [1, 0, 5, 4, 3, 2], [0, 3, 2, 1, 4, 5]⟩,
   ⟨[0, 1, 3, 2, 5, 4], trackPair 0 5, trackPair 2 3, [0, 1, 2, 5, 4, 3], [5, 4, 0, 1, 3, 2]⟩,
   ⟨[0, 1, 3, 2, 5, 4], trackPair 0 5, trackPair 4 3, [5, 4, 0, 1, 2, 3], [0, 1, 3, 2, 5, 4]⟩,
   ⟨[0, 1, 3, 2, 5, 4], trackPair 4 3, trackPair 2 5, [4, 5, 0, 1, 3, 2], [3, 2, 1, 0, 4, 5]⟩]

def wishpool_target_prop : Prop :=
  exchangeTable.length = 15 ∧ ∀ row ∈ exchangeTable, certificateHolds row
