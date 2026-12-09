-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Arith.Partitions.BilgiciThetaQuartic

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨q, hq, hdegree, _, hfactor, _⟩ := D5.S3.Arith.Partitions.BilgiciThetaQuartic.result
  exact ⟨q, hq, hdegree, hfactor⟩
