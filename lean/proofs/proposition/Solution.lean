-- trureturing-ref: 780a0667dd08f5c8c192a3aac162200c3af08b9a
import Target
import D5.S3.Topology.QuasiMetric.AgyingiGaba83

theorem wishpool_solution : wishpool_target_prop := by
  intro X order Q
  let sourceSpace : D5.S3.Topology.QuasiMetric.AgyingiGaba83.Space X :=
    ⟨Q.d, Q.nonneg, Q.triangle, Q.zero_iff, Q.hyperconvex⟩
  exact D5.S3.Topology.QuasiMetric.AgyingiGaba83.problem8_3 sourceSpace
